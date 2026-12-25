#!/usr/bin/env python3
"""versions.py TREE [LIMIT=1000] [SMP=260] [N1=250000] [N4=2000000] [JOB=1] [ONLY=name,name]      speed of some versions of the engine on this machine.
TREE = a clone that holds all the commits of the list. Every version is built the way a test worker builds it (profile-build ARCH=native, nets beside the program), all at the same time, and its bench is checked.
Then the versions take turns on the whole machine: as many processes with one thread each as it has processors (at most four), every one with a position of its own (games of the engine's own benchmark), and at the end one process with as many threads.
The order changes every time, so neighbours, clock and drift hit all alike. Result: per cent of speed (nodes a second) over the first version of the list, with one standard error over the positions; clock on the wall and time of the processors."""
import math, os, random, re, selectors, subprocess, sys, time
LIST = [('master of 25 December', '081a29c11188417690398143f650d58d10aa2cf4', '2753196'), ('master of 24 December', '3d0c5c226c15d6eff52c3526767f524dfac6ff73', '2812857'), ('17577227', '17577227279ef39838d220c2791687a9f072a147', '3571102'), ('6cf6d60c', '6cf6d60c67b935674a4029e35e27d04bfaae5dba', '2564248'), ('v11', '4640f8beb90be45e19fc40c24894f0b448948858', '2939432')]
t0 = time.time(); TREE = os.path.abspath(sys.argv[1]); o = dict(a.split('=', 1) for a in sys.argv[2:]); LIM, SMP, N1, N4, JOB = (int(o.get(k, d)) for k, d in (('LIMIT', 1000), ('SMP', 260), ('N1', 250000), ('N4', 2000000), ('JOB', 1)))
if 'ONLY' in o: LIST = [x for x in LIST if x[0] in o['ONLY'].split(',')]
W = os.path.abspath('w'); os.makedirs(W, exist_ok=True); LINUX = sys.platform.startswith('linux')
def ask(*c): return subprocess.run(c, capture_output=True, text=True).stdout.strip()
cpu = re.sub(r'\s+', ' ', ' '.join(l.split(':', 1)[1].strip() for l in ask('lscpu').split('\n') if re.match(r'(Model name|Vendor ID|CPU family|Model):', l.strip()))) if LINUX else ask('sysctl', '-n', 'machdep.cpu.brand_string')
CP = o['CPUS'].split(',') if 'CPUS' in o else [str(i) for i in range(min(4, os.cpu_count()))]; COMP = o.get('COMP', 'gcc'); H1 = int(o.get('HASH', 64))
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\n', '%0A') if 'GITHUB_ACTIONS' in os.environ else f'--- {title}\n{text}', flush=True)
def read(f):
    try: return open(f).read().strip()
    except OSError: return '?'
# 1. builds
B = {}
for name, sha, bench in LIST:
    d = f'{W}/{sha[:8]}'; os.makedirs(d, exist_ok=True); p = subprocess.Popen(['git', '-C', TREE, 'archive', sha], stdout=subprocess.PIPE); subprocess.run(['tar', '-x', '-C', d], stdin=p.stdout, check=True)
    B[name] = subprocess.Popen(['make', '-j2', 'profile-build', 'ARCH=native', 'COMP=' + COMP], cwd=d + '/src', stdout=open(d + '/build.log', 'w'), stderr=subprocess.STDOUT, env={**os.environ, 'CXXFLAGS': '-DNNUE_EMBEDDING_OFF'})
P = {}; text = []
for name, sha, bench in LIST:
    B[name].wait(); d = f'{W}/{sha[:8]}'; log = read(d + '/build.log')
    if B[name].returncode: notice(f'{name} does not build', log[-1500:], 'error'); continue
    P[name] = d
for name, sha, bench in LIST:
    if name not in P: continue
    d = P[name]; r = subprocess.run(['./stockfish', 'bench'], cwd=d + '/src', capture_output=True, text=True); m = re.search(r'Nodes searched\s*:\s*(\d+)', r.stderr); a = re.search(r'Compilation architecture\s*:\s*(\S+)', subprocess.run(['./stockfish', 'compiler'], cwd=d + '/src', capture_output=True, text=True).stdout)
    text.append(f'{name}: {(a and a[1]) or "?"}, bench {m and m[1]}' + ('' if m and m[1] == bench else f' INSTEAD OF {bench}'))
notice('machine', f'{cpu}, {os.cpu_count()} CPUs, last cache {read("/sys/devices/system/cpu/cpu0/cache/index3/size")}, second cache {read("/sys/devices/system/cpu/cpu0/cache/index2/size")}, one core = CPUs {read("/sys/devices/system/cpu/cpu0/topology/thread_siblings_list")}, kernel {os.uname().release}, '
       + ask('clang' if COMP == 'clang' else 'g++', '--version').split('\n')[0] + f'; built after {time.time() - t0:.0f} s\n' + '\n'.join(text))
if LIST[0][0] not in P: sys.exit('the first version is missing')
src = subprocess.run(['git', '-C', TREE, 'show', LIST[-1][1] + ':src/benchmark.cpp'], capture_output=True, text=True).stdout; i = src.index('BenchmarkPositions = {'); G = [re.findall(r'"([^"]+)"', g) for g in re.findall(r'\{\{(.*?)\}\}|\{((?:\s*"[^"]+",?)+)\s*\}', src[i:], re.S) for g in g if g]; G = [g for g in G if len(g) > 10]
class Engine:
    def __init__(e, prog, threads, hash, cpus):
        e.q = subprocess.Popen((['taskset', '-c', cpus] if LINUX else []) + [prog + '/src/stockfish'], cwd=prog + '/src', stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0); e.fd = e.q.stdout.fileno(); e.q.stdin.write(f'setoption name Threads value {threads}\nsetoption name Hash value {hash}\nisready\n'.encode())
    def ready(e):
        b = b''
        while b'readyok' not in b:
            c = os.read(e.fd, 65536); b += c
            if not c: sys.exit('a program has ended at its start')
    def used(e): return 0 if not LINUX else sum(int(open(f'/proc/{e.q.pid}/task/{t}/schedstat').read().split()[0]) for t in os.listdir(f'/proc/{e.q.pid}/task')) / 1e9
    def memory(e):      # MB in use, shared memory on huge pages, other memory on huge pages
        try: t = open(f'/proc/{e.q.pid}/smaps_rollup').read(); g = lambda k: sum(int(x) for x in re.findall(rf'^{k}:\s+(\d+) kB', t, re.M)) // 1024; return f"{g('Rss')} MB, of it shared {g('Pss_Shmem') if 'Pss_Shmem' in t else '?'}, shared on huge pages {g('ShmemPmdMapped') + g('FilePmdMapped')}, other huge pages {g('AnonHugePages')}"
        except OSError: return '?'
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
    sel.close(); return [(w, e.used() - x, int((re.findall(rb' nodes (\d+)', b) or [1])[-1])) for w, e, x, b in zip(T, E, u, buf)]
def trim(v): v = sorted(v); k = len(v) // 10; w = v[k:len(v) - k]; m = sum(w) / len(w); sd = math.sqrt(sum((min(max(x, w[0]), w[-1]) - m) ** 2 for x in v) / max(1, len(v) - 1)); return m, sd / max(.5, (len(w) / len(v))) / math.sqrt(len(v))
def race(E, F, n, until, seed):
    [go(q, F(0), n // 2) for q in E.values()]; rnd = random.Random(seed); Y = {p: ([], []) for p in E}; V = {p: [] for p in E}; c = 0; order = list(E); el = 0; first = LIST[0][0]
    while time.time() + el < until or c < 4:
        t2 = time.time(); order = order[::-1] if c % 2 else rnd.sample(list(E), len(E)); r = {p: go(E[p], F(c), n) for p in order}; el = time.time() - t2
        for j in (0, 1):
            y = {p: -sum(math.log(max(x[j], 1e-9) / max(1, x[2])) for x in r[p]) / len(r[p]) for p in E}
            for p in E: Y[p][j].append(100 * (y[p] - y[first]))
        for p in E: V[p].append(sum(x[2] / x[0] for x in r[p]))
        c += 1
    return {p: (trim(Y[p][0]), trim(Y[p][1])) for p in E}, c, {p: sum(V[p]) / len(V[p]) for p in E}
def start(threads, hash, cpus):
    E = {p: [] for p in P}
    for c in cpus:
        for p in P: E[p].append(Engine(P[p], threads, hash, c)); E[p][-1].ready()
    return E
def say(title, R, c, V, extra): notice(title, f'{c} rounds, {extra}; version | over {LIST[0][0]}: clock, processor time | nodes a second of the machine\n' + '\n'.join(f'{p} | {R[p][0][0]:+.2f} +- {R[p][0][1]:.2f}, {R[p][1][0]:+.2f} +- {R[p][1][1]:.2f} | {V[p] / 1e6:.3f} M' for p in R))
if 'GITHUB_ACTIONS' in os.environ: subprocess.run(['sudo', '-n', 'sh', '-c', 'sync; echo 3 > /proc/sys/vm/drop_caches; echo 1 > /proc/sys/vm/compact_memory' if LINUX else 'purge'], stderr=subprocess.DEVNULL)      # free memory in large pieces: every program finds huge pages
g = lambda c, k: (lambda q, c: q[c % len(q)])(G[(k + JOB) % len(G)], c * 3 + 7 * JOB)
E = start(1, H1, CP); R, c, V = race(E, lambda c: [g(c, k) for k in range(len(CP))], N1, t0 + LIM - SMP, f'{JOB} one'); [e.end() for q in E.values() for e in q]; say(f'one thread, {len(CP)} processes', R, c, V, f'{N1} nodes, hash {H1}')
E = start(len(CP), 4 * H1, [','.join(CP)]); R, c, V = race(E, lambda c: [g(c // 5, c % 5)], N4, t0 + LIM, f'{JOB} four'); LINUX and notice('memory', '\n'.join(f'{p}: {q[0].memory()}' for p, q in E.items()) + '\nshared memory on huge pages by the system: ' + read('/sys/kernel/mm/transparent_hugepage/shmem_enabled') + ', others: ' + read('/sys/kernel/mm/transparent_hugepage/enabled')); [e.end() for q in E.values() for e in q]; say(f'{len(CP)} threads, one process', R, c, V, f'{N4} nodes, hash {4 * H1}')
print(f'end after {time.time() - t0:.0f} s')
