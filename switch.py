#!/usr/bin/env python3
"""switch.py SOURCE [LIMIT=1080] [ARCHS=x86-64-bmi2,x86-64-avx512] [TRAIN=13] [COMP=gcc] [JOB=1] [N1=400000] [N4=1000000] [HASH1=64] [HASH4=512] [SHARE=0.3] [BIN=DIR] [SETS=255,254,247,246] [CPUS=0,1,2,3]      what is each kind of prefetch worth on this machine, in a real game?
Builds SOURCE (it knows the command 'fetches N', one bit for each kind) and searches every position with 16 of the 256 settings (a plan in which each kind is on in 8 of them, together with every other kind as often as without it), so each search tells something about all eight and no start or build of a program lies between them.
First part: one process with four threads, one hash, N4 nodes of all threads together, processor time of all threads (what a neighbour takes away does not count) and the wall. Second part (SHARE of the time): four processes with one thread each, new game before every search, so all settings search the same tree.
SETS: only these settings, for the question what one or two kinds are worth while all others are on.
Result: per cent of speed that each kind brings, with one standard error over the positions."""
import math, os, random, re, selectors, subprocess, sys, time
t0 = float(os.environ.get('T0') or time.time()); SRC = os.path.abspath(sys.argv[1]); o = dict(a.split('=', 1) for a in sys.argv[2:]); LIM, JOB, N1, N4, H1, H4 = (int(o.get(k, d)) for k, d in (('LIMIT', 1080), ('JOB', 1), ('N1', 400000), ('N4', 1000000), ('HASH1', 64), ('HASH4', 512))); SH = float(o.get('SHARE', .3)); COMP = o.get('COMP', 'gcc'); t = o.get('TRAIN', '13'); CP = o.get('CPUS', '0,1,2,3').split(',')
info = open('/proc/cpuinfo').read(); m = re.search(r'^(?:flags|Features)\s*:\s*(.*)$', info, re.M); flags = set(m[1].split()) if m else set(); m = re.search(r'^model name\s*:\s*(.*)$', info, re.M); cpu = m[1] if m else os.uname().machine
KIND = ['correction entry with the hash entry', 'first lines of the rows', 'history rows of the quiet moves', 'hash entry before the exchange test', 'pawn history and corrections in do_move', 'continuation corrections', 'changed rows into the second level (AVX-512, ARM)', 'next tile of the rows (AVX2)']
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\n', '%0A') if 'GITHUB_ACTIONS' in os.environ else f'--- {title}\n{text}', flush=True)
def read(f):
    try: return open(f).read().strip()
    except OSError: return '?'
src = open(f'{SRC}/src/benchmark.cpp').read(); i = src.index('BenchmarkPositions = {'); G = [re.findall(r'"([^"]+)"', g) for g in re.findall(r'\{\s*((?:"[^"]+",?\s*)+)\}', src[i:])][:5]
notice('machine', f'{cpu}, {os.cpu_count()} CPUs, last cache {read("/sys/devices/system/cpu/cpu0/cache/index3/size")} for CPUs {read("/sys/devices/system/cpu/cpu0/cache/index3/shared_cpu_list")}, one core = CPUs {read("/sys/devices/system/cpu/cpu0/topology/thread_siblings_list")}, Linux {os.uname().release}, huge pages {read("/sys/kernel/mm/transparent_hugepage/enabled")}')
A = [a for a in o.get('ARCHS', 'x86-64-bmi2,x86-64-avx512').split(',') if 'avx512' not in a or {'avx512f', 'avx512bw', 'avx512dq', 'avx512vl'} <= flags]; prog = {}
if 'BIN' in o: prog = {a: f'{o["BIN"]}/{a}' for a in A if os.path.exists(f'{o["BIN"]}/{a}')}
else:
    subprocess.run(['make', 'net'], cwd=f'{SRC}/src', check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); os.makedirs('bin', exist_ok=True); run = {}
    for a in A: subprocess.run(['cp', '-r', SRC, f'tree-{a}'], check=True); run[a] = subprocess.Popen(['make', '-j3', 'profile-build', f'ARCH={a}', f'COMP={COMP}', f'PGOBENCH=./stockfish bench 16 1 {t}'], cwd=f'tree-{a}/src', stdout=open(f'{a}.log', 'w'), stderr=subprocess.STDOUT)
    for a, p in run.items():
        if p.wait(): notice(f'build {a} fails', read(f'{a}.log')[-1500:], 'error')
        else: os.replace(f'tree-{a}/src/stockfish', f'bin/{a}'); prog[a] = os.path.abspath(f'bin/{a}')
print(f'built after {time.time() - t0:.0f} s', flush=True)
class Engine:
    def __init__(e, prog, threads, hash, cpus):
        e.q = subprocess.Popen(['taskset', '-c', cpus, prog], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0); e.fd = e.q.stdout.fileno(); e.say(f'setoption name Threads value {threads}\nsetoption name Hash value {hash}\nisready'); b = b''
        while b'readyok' not in b:
            c = os.read(e.fd, 65536); b += c
            if not c: sys.exit(f'{prog} has ended')
    def say(e, s): e.q.stdin.write((s + '\n').encode())
    def used(e): return sum(int(open(f'/proc/{e.q.pid}/task/{t}/schedstat').read().split()[0]) for t in os.listdir(f'/proc/{e.q.pid}/task')) / 1e9
    def huge(e): return sum(int(x) for x in re.findall(r'^(?:AnonHugePages|ShmemPmdMapped):\s*(\d+)', read(f'/proc/{e.q.pid}/smaps_rollup'), re.M)) // 1024
    def end(e): e.say('quit'); e.q.wait()
def go(E, F, n, before):
    sel = selectors.DefaultSelector(); buf = [b''] * len(E); T = [0] * len(E)
    for k, e in enumerate(E): e.say(before + '\nisready'); b = b''; sel.register(e.fd, selectors.EVENT_READ, k)
    for e in E:
        b = b''
        while b'readyok' not in b: b += os.read(e.fd, 65536)
    u = [e.used() for e in E]; s = time.perf_counter(); left = len(E)
    for e, f in zip(E, F): e.say(f'position fen {f}\ngo nodes {n}')
    while left:
        for key, _ in sel.select():
            k = key.data; c = os.read(key.fd, 65536); buf[k] = buf[k][-1500:] + c
            if not c: sys.exit('a program has ended')
            if not T[k] and b'\nbestmove' in buf[k] and buf[k].endswith(b'\n'): T[k] = time.perf_counter() - s; left -= 1
    sel.close(); return [(w, e.used() - x, int((re.findall(rb' nodes (\d+)', b) or [1])[-1])) for w, e, x, b in zip(T, E, u, buf)]
SETS = [int(x) for x in o['SETS'].split(',')] if 'SETS' in o else None; KS = [k for k in range(8) if SETS is None or len({s >> k & 1 for s in SETS}) > 1]
def plan(c):      # SETS in another order for every position, or 16 settings: kinds 0 to 3 run through all, the other four are products of three of them; signs turned from position to position
    if SETS: L = list(SETS); random.Random(c).shuffle(L); return L
    g = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]; r = random.Random(c); perm = r.sample(range(8), 8); flip = r.randrange(256); L = []
    for x in range(16):
        b = [x >> k & 1 for k in range(4)]; b += [b[p] ^ b[q] ^ b[s] for p, q, s in g]; L.append(sum(b[k] << perm[k] for k in range(8)) ^ flip)
    r.shuffle(L); return L
def part(E, F, n, secs, new):      # per cent that each kind brings: for every position mean of the searches with it minus mean of those without
    Y = [[[] for _ in range(8)] for j in (0, 1)]; t1 = time.time(); c = el = 0; wrong = 0; rest = []
    while time.time() - t1 + el < secs or c < 2:
        t2 = time.time(); r = [(s, go(E, F(c), n, ('ucinewgame\n' if new else '') + f'fetches {s}')) for s in plan(c + 1000 * JOB)]; el = time.time() - t2; c += 1
        if new: wrong += len({tuple(x[2] for x in v) for _, v in r}) > 1
        for j in (0, 1):
            y = {s: -100 * sum(math.log(x[j] / x[2]) for x in v) / len(v) for s, v in r}; on = lambda k: [v for s, v in y.items() if s >> k & 1]; off = lambda k: [v for s, v in y.items() if not s >> k & 1]; ef = {k: sum(on(k)) / len(on(k)) - sum(off(k)) / len(off(k)) for k in KS}
            for k in KS: Y[j][k].append(ef[k])
            if j: g = sum(y.values()) / len(y); rest.append(sum((v - g - sum((ef[k] / 2 if s >> k & 1 else -ef[k] / 2) for k in KS)) ** 2 for s, v in y.items()) / max(1, len(y) - 1 - len(KS)))
    f = lambda v: (sum(v) / len(v), math.sqrt(sum((x - sum(v) / len(v)) ** 2 for x in v) / (len(v) - 1) / len(v))); return c, [[f(v) if v else None for v in Y[j]] for j in (0, 1)], math.sqrt(sum(rest) / len(rest)), wrong
for n, (a, p) in enumerate(prog.items()):
    secs = (LIM - (time.time() - t0)) / (len(prog) - n) - 3; e = Engine(p, len(CP), H4, ','.join(CP)); g = lambda c: G[(c + JOB) % 5][(c // 5 * 5 + 3 * JOB) % 41]; go([e], [g(0)], 4 * N4, 'fetches 255')
    c, (W, C), rest, _ = part([e], lambda c: [g(c + 1)], N4, secs * (1 - SH) - 4, False); hg = e.huge(); e.end(); E = [Engine(p, 1, H1, x) for x in CP]; go(E, [g(k) for k in range(len(E))], N1, 'fetches 255')
    c1, (W1, C1), rest1, wrong = part(E, lambda c: [G[(k + JOB) % 5][(3 * c + 7 * JOB + 19 * (k // 5)) % 41] for k in range(len(E))], N1, secs * SH - 2, True); [x.end() for x in E]
    notice(f'machine {JOB} {a} training {t}', f'one process with {len(CP)} threads: {c} positions x {len(SETS or range(16))} x {N4} nodes, hash {H4}, {hg} MB on huge pages, a search scatters {rest:.1f} % | 4 processes: {c1} positions x {len(SETS or range(16))} x {len(E)} x {N1} nodes, scatter {rest1:.1f} %\nkind of fetch brings, per cent | {len(CP)} threads: processor time, clock | {len(CP)} processes: processor time, clock\n' +
           '\n'.join(f'{1 << k} | {C[k][0]:+.2f} +- {C[k][1]:.2f}, {W[k][0]:+.2f} +- {W[k][1]:.2f} | {C1[k][0]:+.2f} +- {C1[k][1]:.2f}, {W1[k][0]:+.2f} +- {W1[k][1]:.2f} | {KIND[k]}' for k in KS))
    if wrong: notice(f'{a}: not the same tree', f'{wrong} of {c1} positions', 'error')
print(f'end after {time.time() - t0:.0f} s')
