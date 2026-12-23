#!/usr/bin/env python3
"""race.py IN SOURCE [LIMIT=700] [SMP=170] [N1=250000] [N4=1000000] [HASH1=64] [HASH4=256] [JOB=1] [CPUS=0,1,2,3] [ONLY=x86-64-bmi2]      speed of every program that build.py stored in IN, on this machine.
All programs of a build and a training stay in memory. One after the other they get the whole machine: one process on each of four CPUs, each with a position of its own (games of the engine's own benchmark, played on from move to move), N1 nodes; the order of the programs is drawn again for every position and then turned round.
So neighbours, clock and drift hit all alike. All programs search the same tree, node by node, or an error is shown. Two clocks: time on the wall and time of the processors. Last SMP seconds: one process with four threads, first and last step of every build, N4 nodes of all threads together.
Results: per cent of speed over step 0 with one standard error over the positions, and the gain over the line before."""
import math, os, random, re, selectors, subprocess, sys, time
t0 = float(os.environ.get('T0') or time.time()); IN, SRC = map(os.path.abspath, sys.argv[1:3]); o = dict(a.split('=', 1) for a in sys.argv[3:]); LIM, SMP, N1, N4, H1, H4, JOB = (int(o.get(k, d)) for k, d in (('LIMIT', 700), ('SMP', 170), ('N1', 250000), ('N4', 1000000), ('HASH1', 64), ('HASH4', 256), ('JOB', 1)))
CP = o.get('CPUS', '0,1,2,3').split(','); H = os.path.dirname(os.path.abspath(__file__)); B = os.path.abspath('programs'); os.makedirs(B, exist_ok=True); info = open('/proc/cpuinfo').read(); flags = set(re.search(r'^flags\s*:\s*(.*)$', info, re.M)[1].split()); cpu = re.search(r'^model name\s*:\s*(.*)$', info, re.M)[1]
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\n', '%0A') if 'GITHUB_ACTIONS' in os.environ else f'--- {title}\n{text}', flush=True)
def read(f):
    try: return open(f).read().strip()
    except OSError: return '?'
name = {(l.split()[0], int(l.split()[1])): l.split(None, 3)[3].strip() for l in open(f'{H}/plan.txt') if l.strip() and l[0] != '#'}; src = open(f'{SRC}/src/benchmark.cpp').read(); i = src.index('BenchmarkPositions = {'); G = [re.findall(r'"([^"]+)"', g) for g in re.findall(r'\{\s*((?:"[^"]+",?\s*)+)\}', src[i:])][:5]
subprocess.run(['make', 'net'], cwd=f'{SRC}/src', check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); NET = open(f'{SRC}/src/' + [f for f in os.listdir(f'{SRC}/src') if re.fullmatch(r'nn-[0-9a-f]{12}\.nnue', f)][0], 'rb').read()
need = lambda a: ({'avx512f', 'avx512bw', 'avx512dq', 'avx512vl'} if 'avx512' in a else set()) | ({'avx512ifma', 'avx512vbmi', 'avx512_vbmi2', 'avx512_vpopcntdq', 'avx512_bitalg', 'avx512_vnni', 'vpclmulqdq', 'gfni', 'vaes'} if 'icl' in a else set())
P = {}
for f in sorted(os.listdir(IN)):
    m = re.fullmatch(r'(x86-64-\w+)\.(\d+)\.(\w+)\.at', f)
    if m and need(m[1]) <= flags and o.get('ONLY', m[1]) == m[1]: P.setdefault((m[3], m[1]), []).append(int(m[2]))
def put(a, s, t):
    n = f'{B}/{a}.{s}.{t}'
    if not os.path.exists(n): b = open(f'{IN}/{a}.{s}.{t}.cut', 'rb').read(); at = int(open(f'{IN}/{a}.{s}.{t}.at').read()); open(n, 'wb').write(b[:at] + NET + b[at:]); os.chmod(n, 0o755)
    return n
class Engine:
    def __init__(e, prog, threads, hash, cpus):
        e.q = subprocess.Popen(['taskset', '-c', cpus, prog], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0); e.fd = e.q.stdout.fileno(); e.q.stdin.write(f'setoption name Threads value {threads}\nsetoption name Hash value {hash}\nisready\n'.encode())
    def ready(e):
        b = b''
        while b'readyok' not in b:
            c = os.read(e.fd, 65536); b += c
            if not c: sys.exit('a program has ended at its start')
    def used(e): return sum(int(open(f'/proc/{e.q.pid}/task/{t}/schedstat').read().split()[0]) for t in os.listdir(f'/proc/{e.q.pid}/task')) / 1e9
    def huge(e): return sum(int(x) for x in re.findall(r'^(?:AnonHugePages|ShmemPmdMapped):\s*(\d+)', read(f'/proc/{e.q.pid}/smaps_rollup'), re.M)) // 1024
    def end(e): e.q.stdin.write(b'quit\n'); e.q.wait()
def go(E, F, n):      # the engines E search the positions F at the same time: wall seconds, processor seconds, nodes of each
    sel = selectors.DefaultSelector(); buf = [b''] * len(E); T = [0] * len(E); u = [e.used() for e in E]
    for k, e in enumerate(E): sel.register(e.fd, selectors.EVENT_READ, k)
    t = time.perf_counter(); left = len(E)
    for e, f in zip(E, F): e.q.stdin.write(f'position fen {f}\ngo nodes {n}\n'.encode())
    while left:
        for key, _ in sel.select():
            k = key.data; c = os.read(key.fd, 65536); buf[k] = buf[k][-1500:] + c
            if not c: sys.exit('a program has ended')
            if not T[k] and b'\nbestmove' in buf[k] and buf[k].endswith(b'\n'): T[k] = time.perf_counter() - t; left -= 1
    sel.close(); return [(w, e.used() - x, int((re.findall(rb' nodes (\d+)', b) or [0])[-1])) for w, e, x, b in zip(T, E, u, buf)]
def trim(v): v = sorted(v); k = len(v) // 10; w = v[k:len(v) - k]; m = sum(w) / len(w); sd = math.sqrt(sum((min(max(x, w[0]), w[-1]) - m) ** 2 for x in v) / max(1, len(v) - 1)); return m, sd / max(.5, (len(w) / len(v))) / math.sqrt(len(v))
def race(E, F, n, secs, seed):      # E: program -> its engines; F(cycle) -> their positions; until the time secs; per cent of every program against the mean of the cycle
    [go(q, F(0), n // 2) for q in E.values()]      # the first search only warms up
    rnd = random.Random(seed); Y = {p: ([], []) for p in E}; c = 0; order = list(E); wrong = set(); t1 = time.time(); el = 0
    while time.time() + el < secs or c < 2:
        t2 = time.time(); order = order[::-1] if c % 2 else rnd.sample(list(E), len(E)); r = {p: go(E[p], F(c), n) for p in order}; el = time.time() - t2; nodes = {p: tuple(x[2] for x in r[p]) for p in E}
        for j in (0, 1):
            y = {p: -sum(math.log(x[j] / max(1, x[2])) for x in r[p]) / len(r[p]) for p in E}; m = sum(y.values()) / len(y)
            for p in E: Y[p][j].append(100 * (y[p] - m))
        if len(E[order[0]]) > 1: wrong |= {p for p in E if nodes[p] != nodes[min(E)]}
        c += 1
    return {p: (trim(Y[p][0]), trim(Y[p][1])) for p in E}, c, wrong, {p: sum(e.huge() for e in E[p]) for p in E}
def start(L):      # {program: [(file, threads, hash, CPUs) ..]} -> its engines, one of each program at a time (each reads the whole network when it starts)
    E = {p: [] for p in L}
    for k in range(max(map(len, L.values()))):
        for p, v in L.items(): E[p] += [Engine(*x) for x in v[k:k + 1]]
        for p, v in L.items(): [e.ready() for e in E[p][k:k + 1]]
    return E
def tidy():      # free memory in large pieces, so that every program finds huge pages
    if 'GITHUB_ACTIONS' in os.environ: subprocess.run(['sudo', '-n', 'sh', '-c', 'echo 3 > /proc/sys/vm/drop_caches; echo 1 > /proc/sys/vm/compact_memory'], stderr=subprocess.DEVNULL)
diff = lambda a, b: (a[0] - b[0], math.hypot(a[1], b[1]))
steal = lambda: int(read('/proc/stat').split('\n')[0].split()[8]) / 100
s0 = steal(); heats = sorted(P, key=lambda k: (k[0] != '13', k[0], k[1])); notice('machine', f'{cpu}, {re.search(r"cpu family.*: (.*)", info)[1]}/{re.search(r"model.*: (.*)", info)[1]}, {os.cpu_count()} CPUs, last cache {read("/sys/devices/system/cpu/cpu0/cache/index3/size")} for CPUs {read("/sys/devices/system/cpu/cpu0/cache/index3/shared_cpu_list")}, one core = CPUs {read("/sys/devices/system/cpu/cpu0/topology/thread_siblings_list")}, Linux {os.uname().release}, huge pages {read("/sys/kernel/mm/transparent_hugepage/enabled")}, shared {read("/sys/kernel/mm/transparent_hugepage/shmem_enabled")}; begins after {time.time() - t0:.0f} s')
for n, (t, a) in enumerate(heats):
    S = sorted(P[t, a]); secs = (LIM - SMP - (time.time() - t0)) / (len(heats) - n)
    t1 = time.time(); tidy(); F = {s: put(a, s, t) for s in S}; os.sync(); E = start({s: [(F[s], 1, H1, c) for c in CP[:4]] for s in S}); g = lambda c, k: (lambda j, c: G[j][c % len(G[j])])((k + JOB) % 5, c + 7 * JOB + n * 13)
    R, c, wrong, hg = race(E, lambda c: [g(c, k) for k in range(len(CP[:4]))], N1, t1 + secs - 3, f'{JOB} {a} {t}'); [e.end() for q in E.values() for e in q]; L = [f'{len(S)} programs, {c} positions x {len(CP[:4])} CPUs x {N1} nodes; huge pages of a program {min(hg.values())} to {max(hg.values())} MB; step | over step {S[0]}: clock, processor time | over the line before | what is new']
    for i, s in enumerate(S): x = [diff(R[s][j], R[S[0]][j]) for j in (0, 1)]; z = [diff(R[s][j], R[S[max(0, i - 1)]][j]) for j in (0, 1)]; L.append(f'{s} | {x[0][0]:+.2f} +- {x[0][1]:.2f}, {x[1][0]:+.2f} +- {x[1][1]:.2f} | {z[0][0]:+.2f} +- {z[0][1]:.2f}, {z[1][0]:+.2f} +- {z[1][1]:.2f} | {name.get((a, s), "")}')
    notice(f'machine {JOB} {a} training {t}', '\n'.join(L))
    if wrong: notice(f'{a} {t}: not the same tree', str(sorted(wrong)), 'error')
if SMP:
    L = []; A = sorted({a for t, a in P}); U = [(a, s, t) for t, a in heats for s in (min(P[t, a]), max(P[t, a])) if len(P[t, a]) > 1]; E = start({u: [(put(u[0], u[1], u[2]), 4, H4, ','.join(CP))] for u in U}) if U else {}; g = lambda c: [G[(c + JOB) % 5][(c // 5 * 3 + JOB) % 41]]
    R, c, _, hg = race(E, g, N4, t0 + LIM, f'{JOB} smp') if E else ({}, 0, 0, {}); [e.end() for q in E.values() for e in q]
    for t, a in heats:
        s = P[t, a]
        if len(s) > 1: x = [diff(R[a, max(s), t][j], R[a, min(s), t][j]) for j in (0, 1)]; L.append(f'{a} | {t} | {max(s)} over {min(s)} | {x[0][0]:+.2f} +- {x[0][1]:.2f}, {x[1][0]:+.2f} +- {x[1][1]:.2f} | huge pages {hg[a, max(s), t]} and {hg[a, min(s), t]} MB')
    notice(f'machine {JOB} one process with four threads', f'{c} positions x {N4} nodes, hash {H4}; build | training | step over step | clock, processor time\n' + '\n'.join(L))
print(f'end after {time.time() - t0:.0f} s; taken by the host {steal() - s0:.1f} s of processor time')
