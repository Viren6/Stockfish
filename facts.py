#!/usr/bin/env python3
"""facts.py [--bench="16 1 13"] [--runs=3] NAME=PROGRAM ..      What kind of machine is this, on which pages does the program's memory lie, and (Linux, if the machine shows them) what do its counters say a node? Python 3 only."""
import glob, os, re, shutil, subprocess, sys, time
o = dict((a[2:] + '=').split('=', 1) for a in sys.argv[1:] if a.startswith('--')); o = {k: v.rstrip('=') for k, v in o.items()}; P = [a.split('=', 1) for a in sys.argv[1:] if not a.startswith('--')]; BENCH = o.get('bench', '16 1 13').split(); RUNS = o.get('runs', '3'); GH = 'GITHUB_ACTIONS' in os.environ
sh = lambda *c: subprocess.run(c, capture_output=True, text=True, errors='replace')
def notice(title, text): text = text.replace('%', '%25').replace('\n', '%0A') if GH else text; print(f'::notice title={title}::{text}' if GH else f'--- {title}\n{text}', flush=True)
def read(f):
    try: return open(f).read().strip()
    except OSError: return '-'
if sys.platform == 'darwin': T = sh('sysctl', 'machdep.cpu.brand_string', 'hw.ncpu', 'hw.pagesize', 'hw.cachelinesize', 'hw.perflevel0.l1icachesize', 'hw.perflevel0.l1dcachesize', 'hw.perflevel0.l2cachesize', 'hw.l1icachesize', 'hw.l1dcachesize', 'hw.l2cachesize', 'hw.memsize', 'hw.optional.arm.FEAT_DotProd', 'hw.optional.arm.FEAT_I8MM', 'kern.osproductversion').stdout + sh('clang', '--version').stdout.split('\n')[0]
else:
    T = '\n'.join(l for l in sh('lscpu').stdout.split('\n') if re.match(r'(Model name|CPU\(s\)|Thread|Core|L1|L2|L3|Vendor|BogoMIPS|Flags|Hypervisor|CPU max|Stepping|Model:)', l.strip())) + f'\nMIDR {read("/sys/devices/system/cpu/cpu0/regs/identification/midr_el1")}, page {os.sysconf("SC_PAGE_SIZE")} bytes, huge pages {read("/sys/kernel/mm/transparent_hugepage/enabled")}, for shared memory {read("/sys/kernel/mm/transparent_hugepage/shmem_enabled")}, size {read("/sys/kernel/mm/transparent_hugepage/hpage_pmd_size")}, kernel {os.uname().release}\n' + ' '.join(x for l in read('/proc/meminfo').split('\n') if re.match(r'(MemTotal|MemFree|HugePages_Total)', l) for x in l.split()) + '\n' + sh('sh', '-c', 'g++ --version | head -1; clang++ --version 2>/dev/null | head -1').stdout
for name, p in P[:3]:      # the program's large pieces of memory while it searches, and on which pages they lie
    if sys.platform == 'darwin': break
    w = subprocess.Popen([os.path.abspath(p), 'bench', *BENCH], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); time.sleep(1.2); M = []; cur = ''
    for l in read(f'/proc/{w.pid}/smaps').split('\n'):
        if re.match(r'^[0-9a-f]+-[0-9a-f]+ ', l): f = l.split(None, 5); cur = os.path.basename(f[5]) if len(f) > 5 else 'anonymous'; M.append([cur, {}])
        elif M and ':' in l and l.split()[-1] == 'kB': k = l.split(); M[-1][1][k[0][:-1]] = int(k[1])
    w.wait(); T += f'\nmemory of {name} in MB (resident, of it on huge pages): ' + ', '.join(f'{a[:28]} {m.get("Rss", 0) / 1024:.0f}/{(m.get("AnonHugePages", 0) + m.get("ShmemPmdMapped", 0) + m.get("FilePmdMapped", 0)) / 1024:.0f}' for a, m in sorted(M, key=lambda t: -t[1].get('Rss', 0))[:6] if m.get('Rss', 0) > 900)
notice('the machine', T)
perf = next((p for p in [shutil.which('perf')] + sorted(glob.glob('/usr/lib/linux-tools*/*/perf')) + sorted(glob.glob('/usr/lib/linux-tools-*/perf')) if p and sh(p, '--version').returncode == 0 and sh(p, 'stat', '-e', 'task-clock', 'true').returncode == 0), None)
if perf and sys.platform != 'darwin':
    E = dict(cycles='r0011', instructions='r0008', branches='r0021', branch_misses='r0010', stall_front='r0023', stall_back='r0024', L1D_refill='r0003', L1D_reads='r0004', L2_refill='r0017', L3_miss_read='r0037', L1I_refill='r0001', L1D_TLB_refill='r0005', L2_TLB_refill='r002d', data_table_walks='r0034', L1I_TLB_refill='r0002', code_table_walks='r0035') if os.uname().machine == 'aarch64' else dict(cycles='cycles', instructions='instructions', branch_misses='branch-misses', cache_misses='cache-misses')
    K = [k for k in E if k != 'cycles']; R = {n: {} for n, _ in P}; note = ''
    for name, p in P:
        for g in [K[i:i + 5] for i in range(0, len(K), 5)]:
            r = sh(perf, 'stat', '-x', '\t', '-r', RUNS, '-e', '{' + ','.join(E[k] + ':u' for k in ['cycles'] + g) + '}', os.path.abspath(p), 'bench', *BENCH); L = [l.split('\t') for l in r.stderr.split('\n') if l.count('\t') >= 4]; nd = re.search(r'Nodes searched\s*:\s*(\d+)', r.stderr)
            for k, l in zip(['cycles'] + g, L):
                if l[0].replace('.', '').isdigit() and nd: R[name].setdefault(k, float(l[0]) / int(nd[1]))
                else: note = l[0]
    if any(R.values()): notice('counters a node', 'counter | ' + ' | '.join(n for n, _ in P) + '\n' + '\n'.join(f'{k} | ' + ' | '.join(f'{R[n].get(k, float("nan")):.3f}' for n, _ in P) for k in E))
    else: notice('counters a node', f'the machine shows no counters: {note}')
elif sys.platform != 'darwin': notice('counters a node', 'no perf for this kernel')
