#!/usr/bin/env python3
"""pairs.py ROUNDS DEPTH OLD NEW [OLD NEW ..]   how much faster is NEW? Both programs search the same nodes (bench), taking turns: OLD NEW, NEW OLD, ... so that a machine that slows down slows both.
Every pair of programs gives the mean of the ratios of its times with the error; the last line is the mean of the pairs. Stops if the two do not search the same number of nodes."""
import math, os, platform, re, statistics as st, subprocess, sys

rounds, depth = int(sys.argv[1]), sys.argv[2]
progs = [os.path.abspath(p) for p in sys.argv[3:]]

def run(p):
    o = subprocess.run([p, 'bench', '16', '1', depth], capture_output=True, text=True)
    t = o.stderr + o.stdout
    return int(re.search(r'Nodes searched\s*:\s*(\d+)', t)[1]), int(re.search(r'Total time \(ms\)\s*:\s*(\d+)', t)[1])

def output(*c):
    try: return subprocess.run(c, capture_output=True, text=True).stdout
    except OSError: return ''

def cpu():
    m = re.search(r'Model name:\s*(.+)', output('lscpu')) or re.search(r'model name\s*:\s*(.+)', output('cat', '/proc/cpuinfo'))
    return m[1].strip() if m else output('sysctl', '-n', 'machdep.cpu.brand_string').strip() or platform.processor()

parts, all_r, speed, nodes = [], [], [], 0
for old, new in zip(progs[::2], progs[1::2]):
    a, b = run(old), run(new)                      # first runs: files into memory, not counted
    if a[0] != b[0]: sys.exit(f'::error::different searches: {a[0]} and {b[0]} nodes')
    nodes, r = a[0], []
    for i in range(rounds):
        if i % 2: y = run(new); x = run(old)
        else: x = run(old); y = run(new)
        r.append(100 * math.log(x[1] / y[1])); speed.append(x[0] / x[1] * 1000)
    m, e = st.mean(r), st.stdev(r) / math.sqrt(len(r))
    parts.append((m, e)); all_r += r
    print(f'{os.path.basename(old)} {os.path.basename(new)}: {m:+.2f} +- {e:.2f} %, median {st.median(r):+.2f}', flush=True)
m = st.mean(p[0] for p in parts); e = math.sqrt(sum(p[1] ** 2 for p in parts)) / len(parts)
arch = re.search(r'Compilation architecture\s*:\s*(\S+)', output(progs[0], 'compiler'))
line = (f'{100 * (math.exp(m / 100) - 1):+.2f} +- {e:.2f} % (builds {" ".join(f"{p[0]:+.2f}" for p in parts)}; median {st.median(all_r):+.2f}), '
        f'{len(all_r)} pairs of {nodes:,} nodes, {st.median(speed):,.0f} nodes a second, {arch[1] if arch else "?"}, {cpu()}')
print(line)
if os.environ.get('GITHUB_ACTIONS'): print(f"::notice title={os.environ.get('NAME', 'speed')}::{line}")
if os.environ.get('GITHUB_STEP_SUMMARY'): open(os.environ['GITHUB_STEP_SUMMARY'], 'a').write(f"**{os.environ.get('NAME', '')}**: {line}\n")
