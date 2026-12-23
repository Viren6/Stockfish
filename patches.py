#!/usr/bin/env python3
"""patches.py --arch=armv8-dotprod --comp=clang --nodes=3119618 [--train=13,12] [--places=4] [--bench="16 1 12"] [--limit=640] [--id=NAME] BASE_DIR DIFF ..      What is each patch worth on this machine, in per cent of speed? Python 3 only; beside it latin.py.
For each depth in --train the base and every patch (git apply -p1 on a copy of BASE_DIR) are built with their own profile, several builds side by side; every program must search exactly --nodes nodes in bench. Then they race in groups of --places programs, one a core, the base in each group,
free places get a copy of the base (its result must be 0: the null). The races take the time that is left until --limit seconds after the start of the script. One notice a patch: per cent faster than the base by clock and by processor time, for each training apart and together."""
import math, os, re, shutil, subprocess, sys, time
t0 = float(os.environ.get('T0') or time.time()); o = dict((a[2:] + '=').split('=', 1) for a in sys.argv[1:] if a.startswith('--')); o = {k: v[:-1] for k, v in o.items()}; F = [a for a in sys.argv[1:] if not a.startswith('--')]; BASE, DIFF = os.path.abspath(F[0]), F[1:]; HERE = os.path.dirname(os.path.abspath(__file__))
ARCH, COMP, TRAIN, PL, BENCH, LIM, ID, NODES = o['arch'], o['comp'], o.get('train', '13,12').split(','), int(o.get('places', 4)), o.get('bench', '16 1 12'), float(o.get('limit', 640)), o.get('id', 'race'), o.get('nodes', '3119618'); GH = 'GITHUB_ACTIONS' in os.environ
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\n', '%0A') if GH else f'--- {title}\n{text}', flush=True)
name = lambda d: re.sub(r'[^A-Za-z0-9_.-]', '_', os.path.basename(d)[:-5] if d.endswith('.diff') else os.path.basename(d)); W = os.path.abspath('trees'); os.makedirs(W, exist_ok=True); os.makedirs('bin', exist_ok=True)
subprocess.run(['make', 'net'], cwd=f'{BASE}/src', check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); V, bad = ['base'], []
for d in DIFF:      # every patch must apply, else it is left out and said so
    shutil.copytree(BASE, f'{W}/{name(d)}', symlinks=True, ignore=shutil.ignore_patterns('.git')); r = subprocess.run(['git', 'apply', '-p1', '--whitespace=nowarn', os.path.abspath(d)], cwd=f'{W}/{name(d)}', capture_output=True, text=True, env={**os.environ, 'GIT_CEILING_DIRECTORIES': W})
    if r.returncode: notice(f'{name(d)} does not apply', r.stderr[-1500:], 'error'); bad.append(name(d))
    else: V.append(name(d))
jobs = [(v, s) for s in TRAIN for v in V]; run, todo, T = {}, list(jobs), {}
def begin(v, s):
    t = f'{W}/{v}-{s}'; shutil.copytree(BASE if v == 'base' else f'{W}/{v}', t, symlinks=True, ignore=shutil.ignore_patterns('.git')); f = open(f'{t}/build.log', 'w')
    return subprocess.Popen(['make', '-j2', 'profile-build', f'ARCH={ARCH}', f'COMP={COMP}', f'PGOBENCH=./stockfish bench 16 1 {s}'], cwd=f'{t}/src', stdout=f, stderr=subprocess.STDOUT), time.time()
side = int(o.get('side', os.cpu_count() or 2)); ok = {}
while todo or run:
    while todo and len(run) < side: q = todo.pop(0); run[q] = begin(*q)
    time.sleep(.5)
    for q, (p, b) in list(run.items()):
        if p.poll() is None: continue
        del run[q]; T[q] = time.time() - b; t = f'{W}/{q[0]}-{q[1]}'
        if p.returncode: notice(f'build of {q[0]} fails', open(f'{t}/build.log').read()[-1800:], 'error'); continue
        ok[q] = f'bin/{q[0]}-{q[1]}'; shutil.move(f'{t}/src/stockfish', ok[q])
print('built after', f'{time.time() - t0:.0f} s:', ', '.join(f'{v}-{s} {x:.0f} s' for (v, s), x in T.items()), flush=True); good = {}
for q, p in ok.items():      # the same tree of moves as the base?
    r = subprocess.run([os.path.abspath(p), 'bench'], capture_output=True, text=True); m = re.search(r'Nodes searched\s*:\s*(\d+)', r.stderr)
    if m and m[1] == NODES: good[q] = p
    else: notice(f'{q[0]} is not the same search', f'bench {m[1] if m else r.stderr[-300:]} instead of {NODES}', 'error')
G = []      # the races: base first, then up to PL - 1 patches, copies of the base in free places
for s in TRAIN:
    P = [v for v in V[1:] if (v, s) in good]
    if ('base', s) not in good: continue
    for i in range(0, max(1, len(P)), PL - 1):
        g = P[i:i + PL - 1]; c = [f'null{k + 1}' for k in range(PL - 1 - len(g))]
        for k in c: shutil.copy2(good['base', s], f'bin/{k}-{s}-{i}')
        G.append((s, [('base', good['base', s])] + [(v, good[v, s]) for v in g] + [(k, f'bin/{k}-{s}-{i}') for k in c]))
R, left = {}, None
for n, (s, g) in enumerate(G):
    t1 = time.time(); subprocess.run([os.path.abspath(g[0][1]), 'bench', *BENCH.split()], capture_output=True); one = (time.time() - t1) * 1.12; left = LIM - (time.time() - t0); rounds = max(2 * PL, int(left / (len(G) - n) / one) // (2 * PL) * 2 * PL)
    r = subprocess.run([sys.executable, f'{HERE}/latin.py', f'--rounds={rounds}', f'--bench={BENCH}', *[f'{a}={b}' for a, b in g]], capture_output=True, text=True); print(f'training {s}, {rounds} rounds\n{r.stdout}{r.stderr}', flush=True)
    for m in re.finditer(r'^(\S+)\s+([\d.]+) thousand nodes a second \| clock\s+([-+\d.]+) \+- ([\d.]+), halves \S+ \S+ \| processor time\s+([-+\d.]+) \+- ([\d.]+)', r.stdout, re.M): R.setdefault(m[1], []).append((s, *map(float, m.groups()[1:])))
L = ['patch | together: clock, processor time | each training: clock, processor time | thousand nodes a second']
for v in V[1:] + sorted(k for k in R if re.fullmatch(r'null\d+', k)):
    x = R.get(v)
    if not x: L.append(f'{v} | no result'); continue
    def pool(a, b): w = [1 / max(.01, t[b]) ** 2 for t in x]; return f'{sum(t[a] * c for t, c in zip(x, w)) / sum(w):+.2f} +- {1 / math.sqrt(sum(w)):.2f}'
    L.append(f'{v} | {pool(2, 3)}, {pool(4, 5)} | ' + '; '.join(f'{t[0]}: {t[2]:+.2f} +- {t[3]:.2f}, {t[4]:+.2f} +- {t[5]:.2f}' for t in x) + ' | ' + ' '.join(f'{t[1]:.0f}' for t in x))
notice(f'{ID} per cent faster than the base', '\n'.join(L)); print(f'{time.time() - t0:.0f} s'); sys.exit(1 if bad or len(good) < len(jobs) else 0)
