#!/usr/bin/env python3
"""nets8.py TREE [LIMIT=700] [N=5000000]     speed with four and eight threads on this machine: master, version 11 with its four networks, version 11 with its first network alone; and the bench of version 11 with each network alone.
From four threads on version 11 changes its network during a search, with fewer threads it does not: that mode has not been measured on Macs yet."""
import math, os, random, re, shutil, subprocess, sys, time
t0 = time.time(); TREE = os.path.abspath(sys.argv[1]); o = dict(a.split('=', 1) for a in sys.argv[2:]); LIM, N = int(o.get('LIMIT', 700)), int(o.get('N', 5000000)); COMP = o.get('COMP', 'clang')
V = {'master': '081a29c11188417690398143f650d58d10aa2cf4', 'v11': '4640f8beb90be45e19fc40c24894f0b448948858'}; NETS = ['nn-36f9fbc7c134', 'nn-c4ea7c94357a', 'nn-f40090073e75', 'nn-891665d6141b']
LINUX = sys.platform.startswith('linux'); W = os.path.abspath('w'); os.makedirs(W, exist_ok=True)
def ask(*c): return subprocess.run(c, capture_output=True, text=True).stdout.strip()
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\n', '%0A') if 'GITHUB_ACTIONS' in os.environ else f'--- {title}\n{text}', flush=True)
B = {}
for n, sha in V.items():
    d = f'{W}/{n}'; os.makedirs(d, exist_ok=True); p = subprocess.Popen(['git', '-C', TREE, 'archive', sha], stdout=subprocess.PIPE); subprocess.run(['tar', '-x', '-C', d], stdin=p.stdout, check=True)
    B[n] = subprocess.Popen(['make', '-j3', 'profile-build', 'ARCH=native', 'COMP=' + COMP], cwd=d + '/src', stdout=open(d + '/build.log', 'w'), stderr=subprocess.STDOUT, env={**os.environ, 'CXXFLAGS': '-DNNUE_EMBEDDING_OFF'})
for n in V:
    if B[n].wait(): notice(f'{n} does not build', open(f'{W}/{n}/build.log').read()[-1500:], 'error'); sys.exit(1)
S = f'{W}/v11/src'; cpu = ask('sysctl', '-n', 'machdep.cpu.brand_string') if not LINUX else re.sub(r'\s+', ' ', ' '.join(l.split(':', 1)[1] for l in ask('lscpu').split('\n') if l.strip().startswith('Model name')))
def bench(net):
    c = '' if net is None else f'setoption name EvalFile value {net}\n'; r = subprocess.run(['./stockfish'], input=c + 'bench\nquit\n', cwd=S, capture_output=True, text=True); m = re.search(r'Nodes searched\s*:\s*(\d+)', r.stderr); return m and m[1]
for i, n in enumerate(NETS): shutil.copy(f'{S}/{n}.nnue', f'{S}/alone{i}.nnue')
extra = '' if LINUX else ', '.join(ask('sysctl', k) for k in ('hw.memsize', 'hw.pagesize', 'hw.cachelinesize', 'hw.perflevel0.logicalcpu', 'hw.perflevel1.logicalcpu', 'hw.l2cachesize'))
notice('machine', f'{cpu}, {os.cpu_count()} CPUs {extra}; built after {time.time() - t0:.0f} s; bench ' + ' '.join(str(bench(x)) for x in [None] + [f'alone{i}.nnue' for i in range(4)]))
G = re.findall(r'"([^"]+)"', open(f'{S}/benchmark.cpp').read().split('BenchmarkPositions = {')[1]); G = [g for g in G if g.count('/') == 7]
class Engine:
    def __init__(e, d, threads, net=None):
        e.p = subprocess.Popen([f'{W}/{d}/src/stockfish'], cwd=f'{W}/{d}/src', stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
        e.say(f'setoption name Threads value {threads}', 'setoption name Hash value 256', *([f'setoption name EvalFile value {net}'] if net else []), 'isready')
        while 'readyok' not in e.p.stdout.readline(): pass
    def say(e, *x): e.p.stdin.write('\n'.join(x) + '\n'); e.p.stdin.flush()
    def go(e, fen, n):
        t = time.perf_counter(); e.say('position fen ' + fen, f'go nodes {n}'); nodes = 1
        while True:
            l = e.p.stdout.readline()
            if not l: sys.exit('a program has ended')
            m = re.search(r' nodes (\d+)', l); nodes = int(m[1]) if m else nodes
            if l.startswith('bestmove'): return nodes / (time.perf_counter() - t)
def trim(v): v = sorted(v); k = len(v) // 10; w = v[k:len(v) - k]; m = sum(w) / len(w); return m, math.sqrt(sum((x - m) ** 2 for x in w) / max(1, len(w) - 1) / len(w))
left = time.time() - t0
for j, T in enumerate((4, 8)):
    A = {'master': Engine('master', T), 'v11, four networks': Engine('v11', T), 'v11, first network alone': Engine('v11', T, 'alone0.nnue')}; Y = {a: [] for a in A}; R = {a: [] for a in A}; rnd = random.Random(T); c = 0
    until = t0 + left + (LIM - left) * (j + 1) / 2; [e.go(G[0], N // 2) for e in A.values()]
    while time.time() < until:
        order = rnd.sample(list(A), len(A)); f = G[(c * 7 + int(o.get('JOB', 1)) * 31) % len(G)]; r = {a: A[a].go(f, N) for a in order}; c += 1
        for a in A: Y[a].append(100 * math.log(r[a] / r['master'])); R[a].append(r[a])
    notice(f'{T} threads', f'{c} rounds; per cent of speed over master | nodes a second\n' + '\n'.join(f'{a} | {trim(Y[a])[0]:+.1f} +- {trim(Y[a])[1]:.1f} | {trim(R[a])[0] / 1e6:.3f} M' for a in A))
    for e in A.values(): e.say('quit'); e.p.wait()
