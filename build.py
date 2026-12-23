#!/usr/bin/env python3
"""build.py JOB JOBS SOURCE OUT TRAIN=ARCH:13,12/ARCH:.. [SIDE=8] [MAKEJ=2]      builds this job's share of plan.txt, every program with a profile of its own (TRAIN = depth of the bench it is trained with), several side by side.
Stored without the network, which is the same for all (NAME.cut and the place where it belongs, NAME.at): race.py puts it back. A processor without AVX-512 leaves those programs out."""
import os, re, shutil, subprocess, sys, time
t0 = time.time(); J, K = int(sys.argv[1]), int(sys.argv[2]); S, O = map(os.path.abspath, sys.argv[3:5]); o = dict(a.split('=', 1) for a in sys.argv[5:]); H = os.path.dirname(os.path.abspath(__file__)); os.makedirs(O, exist_ok=True); W = os.path.abspath('trees'); os.makedirs(W, exist_ok=True)
info = open('/proc/cpuinfo').read(); flags = set(re.search(r'^flags\s*:\s*(.*)$', info, re.M)[1].split()); cpu = re.search(r'^model name\s*:\s*(.*)$', info, re.M)[1]; NODES = o.get('NODES', '2812857')
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\n', '%0A') if 'GITHUB_ACTIONS' in os.environ else f'--- {title}\n{text}', flush=True)
plan = [l.split(None, 3) for l in open(f'{H}/plan.txt') if l.strip() and l[0] != '#']; TR = dict(x.split(':') for x in o['TRAIN'].split('/')); n = max(len(v.split(',')) for v in TR.values()); L = [(a, i, c, TR[a].split(',')[k]) for k in range(n) for a, i, c, _ in plan if k < len(TR.get(a, '').split(',')) and a in TR]; mine = [x for n, x in enumerate(L) if n % K == J % K]
need = lambda a: ({'avx512f', 'avx512bw', 'avx512dq', 'avx512vl'} if 'avx512' in a else set()) | ({'avx512ifma', 'avx512vbmi', 'avx512_vbmi2', 'avx512_vpopcntdq', 'avx512_bitalg', 'avx512_vnni', 'vpclmulqdq', 'gfni', 'vaes'} if 'icl' in a else set()); todo = [x for x in mine if need(x[0]) <= flags]; left = len(mine) - len(todo); run = {}; T = {}; bad = []
subprocess.run(['make', 'net'], cwd=f'{S}/src', check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); net = [f for f in os.listdir(f'{S}/src') if re.fullmatch(r'nn-[0-9a-f]{12}\.nnue', f)][0]; N = open(f'{S}/src/{net}', 'rb').read()
def begin(x):
    a, i, c, t = x; d = f'{W}/{a}.{i}.{t}'; os.makedirs(d); p = subprocess.Popen(['git', '-C', S, 'archive', c], stdout=subprocess.PIPE); subprocess.run(['tar', '-x', '-C', d], stdin=p.stdout, check=True); os.symlink(f'{S}/src/{net}', f'{d}/src/{net}'); f = open(f'{d}/build.log', 'w')
    return subprocess.Popen(['make', f'-j{o.get("MAKEJ", 2)}', 'profile-build', f'ARCH={a}', 'COMP=gcc', f'PGOBENCH=./stockfish bench 16 1 {t}'], cwd=f'{d}/src', stdout=f, stderr=subprocess.STDOUT), time.time(), d
while todo or run:
    while todo and len(run) < int(o.get('SIDE', 8)): x = todo.pop(0); run[x] = begin(x)
    time.sleep(.3)
    for x, (p, b, d) in list(run.items()):
        if p.poll() is None: continue
        del run[x]; T[x] = time.time() - b; n = f'{x[0]}.{x[1]}.{x[3]}'; e = f'{d}/src/stockfish'
        if p.returncode: bad.append(f'{n}: build fails: ' + open(f'{d}/build.log').read()[-600:]); continue
        r = subprocess.run([e, 'bench'], capture_output=True, text=True, cwd=f'{d}/src'); m = re.search(r'Nodes searched\s*:\s*(\d+)', r.stderr)
        if not m or m[1] != NODES: bad.append(f'{n}: bench {m[1] if m else r.stderr[-200:]} instead of {NODES}'); continue
        q = open(e, 'rb').read(); at = q.find(N[:65536])
        if at < 0 or q[at:at + len(N)] != N: bad.append(f'{n}: the network is not in the program'); continue
        open(f'{O}/{n}.cut', 'wb').write(q[:at] + q[at + len(N):]); open(f'{O}/{n}.at', 'w').write(str(at)); shutil.rmtree(d)
notice(f'build {J}', f'{cpu}; {len(T) - len(bad)} programs after {time.time() - t0:.0f} s, {left} left out for want of AVX-512: ' + ', '.join(f'{x[0][7:]}.{x[1]}.{x[3]} {s:.0f} s' for x, s in T.items()))
if bad: notice(f'build {J} problems', '\n'.join(bad)[:3500], 'error')
