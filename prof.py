#!/usr/bin/env python3
"""prof.py [--sec=24] [--bench="16 1 13"] [--parts=9] NAME=PROGRAM      (Linux or macOS, Python 3 only; beside it prof.c)   where does a chess program spend its time? Runs the bench until SEC seconds of samples stand, address by address.
Linux: perf (cycles, or the clock of the kernel where the machine shows no counters), else a timer inside the program; macOS: a thread inside the program that looks where the others stand. The program should be built with -g (the code stays the same).
Prints: samples and nanoseconds a node by function (as linked), by the innermost function (inlined ones apart) and by source line; as notices of GitHub (4,000 characters each, at most PARTS of them): the three tables, then the list by address packed with xz and base64:
address TAB samples TAB instruction TAB innermost function TAB its file:line TAB function as linked."""
import base64, bisect, collections, glob, lzma, os, re, shutil, subprocess, sys, tempfile, time
o = dict((a[2:] + '=').split('=', 1) for a in sys.argv[1:] if a.startswith('--')); o = {k: v.rstrip('=') for k, v in o.items()}; NAME, PROG = [a for a in sys.argv[1:] if not a.startswith('--')][0].split('=', 1); PROG = os.path.abspath(PROG)
SEC, PARTS, BENCH = float(o.get('sec', 24)), int(o.get('parts', 9)), o.get('bench', '16 1 13').split(); MAC = sys.platform == 'darwin'; HERE = os.path.dirname(os.path.abspath(__file__)); TMP = tempfile.mkdtemp(); GH = 'GITHUB_ACTIONS' in os.environ
sh = lambda *c, **k: subprocess.run(c, capture_output=True, text=True, errors='replace', **k)
def notice(title, text):
    text = text.replace('%', '%25').replace('\r', '').replace('\n', '%0A'); title = title.replace(',', ' ').replace(':', ' ')
    print(f'::notice title={title}::{text}' if GH else f'--- {title}\n' + text.replace('%0A', '\n').replace('%25', '%')[:3000], flush=True)
def bench(env=None, before=()):
    r = subprocess.run([*before, PROG, 'bench', *BENCH], capture_output=True, text=True, errors='replace', env={**os.environ, **(env or {})}); t = r.stderr + r.stdout; m, s = re.search(r'Nodes searched\s*:\s*(\d+)', t), re.search(r'Total time \(ms\)\s*:\s*(\d+)', t)
    if not m: raise SystemExit(f'::error::no bench: {t[-400:]}')
    return int(m[1]), int(s[1]), t
LIB = f'{TMP}/prof.{"dylib" if MAC else "so"}'; c = sh(*(['clang', '-dynamiclib'] if MAC else ['cc', '-shared', '-fPIC']), '-O2', '-o', LIB, f'{HERE}/prof.c', *([] if MAC else ['-ldl', '-lpthread'])); PRE = 'DYLD_INSERT_LIBRARIES' if MAC else 'LD_PRELOAD'
if not os.path.exists(LIB): raise SystemExit('::error::sampler does not build: ' + c.stderr[-400:].replace('\n', ' '))
bench(); nodes, ms, _ = bench(); print(f'{NAME}: {nodes} nodes in {ms} ms', flush=True)
# ---- samples
perf, ev, how = None, None, ''
if not MAC:
    for p in [shutil.which('perf')] + sorted(glob.glob('/usr/lib/linux-tools*/*/perf')) + sorted(glob.glob('/usr/lib/linux-tools-*/perf')):
        if perf or not p: continue
        for e in ('cycles:u', 'cpu-clock:u'):
            q = sh(p, 'record', '-q', '-e', e, '-F', '4999', '-o', f'{TMP}/t.data', PROG, 'bench', '16', '1', '8')
            k = sh(p, 'script', '-i', f'{TMP}/t.data', '-F', 'ip').stdout.count('\n') if q.returncode == 0 else 0
            if k > 200: perf, ev = p, e; break
            print(f'{p} {e}: {k} samples; {q.stderr[-200:]}', flush=True)
H, X, t0, runs, nd, tm = collections.Counter(), collections.Counter(), time.time(), 0, 0, 0
while time.time() - t0 < SEC or not runs:
    out = f'{TMP}/p{runs}'; env = {'PROF_OUT': out, PRE: LIB, 'PROF_MODE': 'bias' if perf else 'all'}
    a, b, _ = bench(*(({}, [perf, 'record', '-q', '-e', ev, '-F', '4999', '-o', f'{TMP}/d.data', 'env', *[f'{k}={v}' for k, v in env.items()]]) if perf else (env, ()))); nd += a; tm += b; runs += 1
    L = open(out).read().split('\n'); bias = int(L[0].split()[1], 16)
    for l in L[1:]:
        f = l.split()
        if len(f) == 2: H[int(f[0], 16)] += int(f[1])
        elif len(f) >= 3: X[' '.join(f[1:-1])] += int(f[-1])
    if perf:
        for l in sh(perf, 'script', '-i', f'{TMP}/d.data', '-F', 'ip,sym,dso').stdout.split('\n'):
            m = re.match(r'\s*([0-9a-f]+)\s+(.*?)\s*\((.*)\)\s*$', l)
            if not m: continue
            if m[3] == PROG or os.path.basename(m[3]) == os.path.basename(PROG): H[int(m[1], 16) - bias] += 1
            else: X[m[2] + ' (' + os.path.basename(m[3]) + ')'] += 1
how = f'perf {ev}' if perf else 'thread inside the program' if MAC else 'timer inside the program'; n = sum(H.values()); idle = sum(v for k, v in X.items() if re.search('wait|sleep|futex|syscall|psynch|kevent|mach_msg', k)); X = collections.Counter({k: v for k, v in X.items() if not re.search('wait|sleep|futex|syscall|psynch|kevent|mach_msg', k)}); allx = n + sum(X.values()); ns = 1e6 * tm / nd
# ---- names, lines, instructions
A = sorted(H); W = {}; sym = next((p for p in [shutil.which('llvm-symbolizer')] + sorted(glob.glob('/usr/bin/llvm-symbolizer-*')) + sorted(glob.glob('/opt/homebrew/opt/llvm*/bin/llvm-symbolizer')) if p), None)
def short(f):       # Stockfish::(anonymous namespace)::Worker::search<(Stockfish::NodeType)1>(int, int) const -> Worker::search<1>
    f = f.replace('(anonymous namespace)::', '').replace('Stockfish::', '').replace('std::__1::', 'std::'); f = re.sub(r'\((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*\)(?=-?\d)', '', f); out, d = '', 0
    for ch in f:
        if ch == '(': d += 1
        if d == 0: out += ch
        if ch == ')': d -= 1
    out = re.sub(r'\s+const\b|\s*\[clone [^\]]*\]|\.(isra|part|constprop|lto_priv|cold)\.?\d*', '', out).strip(); out = re.sub(r'^(?:[\w:<>,\*& ]+ )(?=[\w:~]+(<.*>)?$)', '', out); return out[:90] or f[:90]
dsym = PROG + '.dSYM'
if MAC and not os.path.exists(dsym): print(sh('dsymutil', PROG, '-o', dsym).stderr[-300:], flush=True)
if sym:
    r = sh(sym, f'--obj={PROG}', *([f'--dsym-hint={dsym}', '--default-arch=arm64'] if MAC else []), '--inlines', '--functions=linkage', '--demangle', input='\n'.join(hex(a) for a in A) + '\n')
    for a, blk in zip(A, r.stdout.split('\n\n')):
        L = [l for l in blk.split('\n') if l]; W[a] = [(short(L[i]), re.sub(r'^.*/', '', re.sub(r':\d+$', '', L[i + 1]))) for i in range(0, len(L) - 1, 2)] or [('?', '?')]
if len(W) < len(A) or sum(w[0][0] in ('?', '??') for w in W.values()) > len(A) / 2:      # no names from the symbolizer: the table of symbols
    print(f'symbolizer {sym}: {len(W)} of {len(A)} named; falling back to nm', flush=True); T = sorted((int(l.split()[0], 16), ' '.join(l.split()[2:])) for l in sh('nm', '-n', PROG).stdout.split('\n') if re.match(r'^[0-9a-f]+ [tTwW] ', l)); K = [t[0] for t in T]; un = sh('c++filt', *(['-_'] if MAC else []), input='\n'.join(t[1] for t in T)).stdout.split('\n')
    for a in A: k = bisect.bisect_right(K, a) - 1; W[a] = [(short(un[k]) if 0 <= k < len(un) else '?', '?')]
dis = {}; od = next((p for p in (shutil.which('objdump'), shutil.which('llvm-objdump')) if p), None)
if od:
    for l in sh(od, '-d', '--no-show-raw-insn', PROG).stdout.split('\n'):
        m = re.match(r'^\s*([0-9a-f]+):\s+(.*)$', l)
        if m: dis[int(m[1], 16)] = re.sub(r'\s+', ' ', re.sub(r'\s*(//|;|#).*$|<.*?>', '', m[2])).strip()
def table(key, top, width):
    C = collections.Counter()
    for a, v in H.items(): C[key(W[a])] += v
    for k, v in X.items(): C['[lib] ' + k] += v
    return '\n'.join(f'{100 * v / allx:5.2f} {ns * v / allx:6.1f} {k[:width]}' for k, v in C.most_common(top))
head = f'{NAME}: {nodes} nodes, {ns:.1f} ns a node ({1e6 / ns:,.0f} thousand nodes a second), {allx} samples in {runs} runs by {how}, {100 * sum(X.values()) / max(1, allx):.1f} % in libraries\nper cent | ns a node | '
notice(f'{NAME} by function as linked', head + 'function as linked\n' + table(lambda w: w[-1][0], 45, 70)); notice(f'{NAME} by innermost function', head + 'innermost function (inlined ones apart)\n' + table(lambda w: w[0][0], 60, 52)); notice(f'{NAME} by source line', head + 'file:line innermost, function\n' + table(lambda w: w[0][1] + ' ' + w[0][0][:34], 62, 60))
room = (PARTS - 3) * 3900; cut = max(1, allx * .0002)
while True:
    T = '\n'.join(f'{a:x}\t{v}\t{dis.get(a, "?")}\t{W[a][0][0]}\t{W[a][0][1]}\t{W[a][-1][0]}' for a, v in sorted(H.items()) if v >= cut); z = base64.b64encode(lzma.compress(f'{NAME} {nodes} nodes {ns:.2f} ns a node, {allx} samples, addresses from {cut:.0f} samples on\n{T}'.encode(), preset=9 | lzma.PRESET_EXTREME)).decode()
    if len(z) <= room: break
    cut *= 1.15
P = [z[i:i + 3900] for i in range(0, len(z), 3900)]
for i, p in enumerate(P): notice(f'{NAME} list part {i + 1} of {len(P)}', p)
print(f'list: {T.count(chr(10)) + 1} addresses with {100 * sum(v for v in H.values() if v >= cut) / max(1, allx):.0f} % of the samples; idle samples left out {idle}; {time.time() - t0:.0f} s'); open(f'{NAME}.list', 'w').write(T); shutil.rmtree(TMP, ignore_errors=True)
