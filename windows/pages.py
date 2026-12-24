#!/usr/bin/env python3
"""pages.py PROGRAM.exe PROBE.exe [LIMIT=1080] [BENCH="64 1 13"] [ID=1]      what are contiguous blocks of 64 KB worth to the engine on this Windows machine? Python 3 of Windows only, nothing else.
One program, so no luck of a build: the variables PAGES, NET and NETNAME choose how it asks for memory. Four ways run at the same time, one a processor, and move one processor on every round (Latin square), so drift, slow processors and the other tenants of the machine are the same for all.
ln(nodes a second) = way + processor + round + rest, by the clock of the bench and by processor time. Every way must search the same number of nodes."""
import ctypes, math, os, re, subprocess, sys, tempfile, time
from ctypes import wintypes as w
t0 = float(os.environ.get('T0') or time.time()); P, PROBE = (os.path.abspath(p) for p in sys.argv[1:3]); o = dict(a.split('=', 1) for a in sys.argv[3:]); LIM, BENCH, ID = float(o.get('LIMIT', 1080)), o.get('BENCH', '64 1 13').split(), o.get('ID', '1')
WAYS = [('today: pages of 4 KB', {'PAGES': '4', 'NET': 'shared'}), ('hash and histories in blocks of 64 KB', {'PAGES': '64', 'NET': 'shared'}), ('the shared net too', {'PAGES': '64', 'NET': '64'}), ('the net too, in own memory', {'PAGES': '64', 'NET': 'own'})]
n = len(WAYS); K = ctypes.WinDLL('kernel32', use_last_error=True); K.SetProcessAffinityMask.argtypes = [w.HANDLE, ctypes.c_size_t]; K.GetProcessTimes.argtypes = [w.HANDLE] + [ctypes.POINTER(w.FILETIME)] * 4
def notice(title, text, kind='notice'): print(f'::{kind} title={title}::' + text.replace('%', '%25').replace('\r', '').replace('\n', '%0A') if 'GITHUB_ACTIONS' in os.environ else f'--- {title}\n{text}', flush=True)
try: probe = subprocess.run([PROBE], capture_output=True, text=True, timeout=200).stdout.strip()
except Exception as e: probe = f'the probe fails: {e!r}'
notice(f'Windows {ID}: a visit to a random page', f'{os.cpu_count()} processors, {probe}')
def start(k, c):
    f = tempfile.TemporaryFile('w+'); p = subprocess.Popen([P, 'bench', *BENCH], stdout=subprocess.DEVNULL, stderr=f, cwd=os.path.dirname(P), env={**os.environ, **WAYS[k][1], 'NETNAME': f'way{k}'})
    ok = K.SetProcessAffinityMask(int(p._handle), 1 << c % (os.cpu_count() or n)); return p, f, bool(ok)
def end(q):
    p, f, ok = q; p.wait(); t = [w.FILETIME() for _ in range(4)]; got = K.GetProcessTimes(int(p._handle), *(ctypes.byref(x) for x in t)); f.seek(0); e = f.read(); f.close()
    return e, sum(x.dwHighDateTime * 2 ** 32 + x.dwLowDateTime for x in t[2:]) / 1e7 if got else 0, ok
def figures(e, cpu):
    m, t = re.search(r'Nodes searched\s*:\s*(\d+)', e), re.search(r'Total time \(ms\)\s*:\s*(\d+)', e)
    if not m or not t: notice(f'Windows {ID}: no bench', e[-1500:], 'error'); sys.exit(1)
    return int(m[1]), math.log(int(m[1]) / max(1, int(t[1]))), math.log(int(m[1]) / 1000 / max(.001, cpu))
first = [end(q) for q in [start(k, k) for k in range(n)]]; said = [sorted(set(re.findall(r'^((?:memory|net) .*?)\r?$', e, re.M))) for e, _, _ in first]; figures(*first[0][:2])
notice(f'Windows {ID}: what the system gave', '\n'.join(f'{WAYS[k][0]}: ' + ('; '.join(re.sub(r'of \d+ bytes ', '', s) if i else s for i, s in enumerate(said[k])) or 'nothing special') + ('' if first[k][2] else ' (not bound)') for k in range(n)))
Y, N, t1, r = {}, set(), time.time(), 0
while r < 8 or time.time() - t0 + 4.4 * (time.time() - t1) / r < LIM:      # four rounds more at a time
    for _ in range(4):
        for k, c, q in [(k, (k + r) % n, start(k, (k + r) % n)) for k in range(n)]:
            e, cpu, _ = end(q); a = figures(e, cpu); N.add(a[0]); Y[k, r] = a[1:], c
        r += 1
R, mean, L = r, lambda v: sum(v) / len(v), []
def fit(j):
    y = {q: v[0][j] for q, v in Y.items()}; g = mean(list(y.values())); p = [mean([y[k, r] for r in range(R)]) for k in range(n)]; ro = [mean([y[k, r] for k in range(n)]) for r in range(R)]; co = [mean([y[q] for q in y if Y[q][1] == c]) for c in range(n)]
    s = math.sqrt(sum((y[k, r] - p[k] - ro[r] - co[Y[k, r][1]] + 2 * g) ** 2 for k, r in y) / max(1, (n - 1) * (R - 2))); return y, p, s * math.sqrt(2 / R), s
A, B = fit(0), fit(1); L.append(f'{R} rounds of bench {" ".join(BENCH)}, {time.time() - t1:.0f} s, rest {100 * A[3]:.2f} % a run by the clock, {100 * B[3]:.2f} by processor time; per cent faster than today: clock (both halves), processor time')
for k in range(n):
    h = [mean([A[0][k, r] - A[0][0, r] for r in range(a * R // 2, (a + 1) * R // 2)]) for a in (0, 1)]
    L.append(f'{WAYS[k][0]}: {100 * (A[1][k] - A[1][0]):+.2f} +- {100 * A[2]:.2f} ({100 * h[0]:+.2f} {100 * h[1]:+.2f}), {100 * (B[1][k] - B[1][0]):+.2f} +- {100 * B[2]:.2f} | {math.exp(A[1][k]):.0f} thousand nodes a second')
notice(f'Windows {ID}: contiguous blocks of 64 KB', '\n'.join(L) + ('' if len(N) == 1 else f'\nNODES DIFFER: {sorted(N)}'), 'notice' if len(N) == 1 else 'error'); print(f'end after {time.time() - t0:.0f} s')
