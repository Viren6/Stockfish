#!/usr/bin/env python3
"""latin.py [--cores=0,1,2,3] [--rounds=32] [--bench="16 1 11"] [--out=runs.tsv] [--notice=TITLE] [--mixed] NAME=PROGRAM NAME=PROGRAM ..      (any machine with Python 3, nothing else)
Speed of up to one program a core on a machine that belongs to others: all programs run at once, one a core, and move one core on every round (Latin square), so drift, slow cores and the load on the third cache are the same for all.
ln(nodes a second) = program + core + round + rest, once by the clock of the bench and once by the processor time (user + system less the start of the program is not taken off: use benches of 2 s and more). Prints every program against the FIRST one with its
standard error, the size of the rest, both halves. rest above 2 %: throw the job away. Several jobs: pool the job means, their scatter is the honest error. Without taskset (macOS) the programs are not bound; the rounds still pair them. Nodes must be the same in every run of a program, and the same for all programs unless --mixed (master beside v4). --notice=TITLE prints the table once more as one line for GitHub."""
import math, os, re, shutil, subprocess, sys, tempfile, time
o = dict((a[2:] + '=').split('=', 1) for a in sys.argv[1:] if a.startswith('--')); o = {k: v[:-1] if v.endswith('=') else v for k, v in o.items()}; P = [a.split('=', 1) if '=' in a else (os.path.basename(a), a) for a in sys.argv[1:] if not a.startswith('--')]
n = len(P); C = [int(c) for c in o['cores'].split(',')] if 'cores' in o else list(range(os.cpu_count() or n)); bind = shutil.which('taskset') is not None; R = max(1, int(o.get('rounds', 32)) // (2 * n)) * 2 * n
if n < 2 or len(C) < n: sys.exit(f'{n} programs need {max(2, n)} cores, there are {len(C)}')
arg = ['bench'] + o.get('bench', '16 1 11').split(); Y = {}; N = {}; t0 = time.time()
def start(k, c): f = tempfile.TemporaryFile('w+'); return subprocess.Popen((['taskset', '-c', str(C[c])] if bind else []) + [os.path.abspath(P[k][1])] + arg, stdout=subprocess.DEVNULL, stderr=f), f
def end(w, f): u = os.wait4(w.pid, 0)[2]; w.returncode = 0; f.seek(0); e = f.read(); f.close(); return e, u.ru_utime + u.ru_stime
for w in [start(k, k) for k in range(n)]: end(*w)      # once for nothing: files and pages come into memory
for r in range(R):
    for k, c, w in [(k, (k + r) % n, start(k, (k + r) % n)) for k in range(n)]:
        e, cpu = end(*w); m = re.search(r'Nodes searched\s*:\s*(\d+)', e); t = re.search(r'Total time \(ms\)\s*:\s*(\d+)', e)
        if not m or not t: sys.exit(f'{P[k][0]} gave no bench: {e[-300:]}')
        Y[k, r] = (math.log(int(m[1]) / max(1, int(t[1]))), math.log(int(m[1]) / 1000 / max(.001, cpu))), c; N.setdefault(k, set()).add(int(m[1]))
mean = lambda v: sum(v) / len(v)
def fit(j):
    y = {q: v[0][j] for q, v in Y.items()}; g = mean(list(y.values())); p = [mean([y[k, r] for r in range(R)]) for k in range(n)]; ro = [mean([y[k, r] for k in range(n)]) for r in range(R)]; co = [mean([y[q] for q in y if Y[q][1] == c]) for c in range(n)]
    s = math.sqrt(sum((y[k, r] - p[k] - ro[r] - co[Y[k, r][1]] + 2 * g) ** 2 for k, r in y) / max(1, (n - 1) * (R - 2))); return y, g, p, ro, co, s, s * math.sqrt(2 / R)
A, B = fit(0), fit(1)
L = []; say = lambda t: (print(t), L.append(t))
for name, (y, g, p, ro, co, s, se) in (('clock', A), ('processor time', B)): say(f'{name:15s} rest {100 * s:.2f} % a run, scatter of the rounds {100 * math.sqrt(mean([(v - g) ** 2 for v in ro])):.1f} %, cores ' + ' '.join(f'{100 * (v - g):+.1f}' for v in co) + ('' if bind else ' (not bound)'))
say(f'{n} programs, {R} rounds of {" ".join(arg)}, {time.time() - t0:.0f} s; against {P[0][0]}, per cent')
for k in range(n):
    h = [mean([A[0][k, r] - A[0][0, r] for r in range(a * R // 2, (a + 1) * R // 2)]) for a in (0, 1)]
    say(f'{P[k][0]:16s} {math.exp(A[2][k]):7.1f} thousand nodes a second | clock {100 * (A[2][k] - A[2][0]):+6.2f} +- {100 * A[6]:.2f}, halves {100 * h[0]:+.2f} {100 * h[1]:+.2f} | processor time {100 * (B[2][k] - B[2][0]):+6.2f} +- {100 * B[6]:.2f} | bench {" ".join(map(str, sorted(N[k])))}' + ('  <- NOT ALWAYS THE SAME' if len(N[k]) > 1 else ''))
if 'out' in o: open(o['out'], 'w').write('program\tround\tcore\tln_clock\tln_cpu\n' + ''.join(f'{P[k][0]}\t{r}\t{c}\t{y[0]:.5f}\t{y[1]:.5f}\n' for (k, r), (y, c) in sorted(Y.items())))
al = set().union(*N.values()); bad = any(len(v) > 1 for v in N.values()) or (len(al) > 1 and 'mixed' not in o)
if bad: say(f'NODES DIFFER: {sorted(al)}')
if 'notice' in o: print(f'::{"error" if bad else "notice"} title={o["notice"]}::' + ' // '.join(re.sub(' +', ' ', t) for t in L).replace('%', '%25'))
sys.exit(1 if bad else 0)
