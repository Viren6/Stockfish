#!/usr/bin/env python3
"""machine.py      Says which x86 processor this is and which builds are worth a race on it; writes list=... for the next step.
Only Intel processors with AVX-512 are of interest: they lower their clock for wide vectors, the older ones a lot."""
import os, re, subprocess
info = open('/proc/cpuinfo').read(); get = lambda k: (re.search(rf'^{k}\s*:\s*(.*)$', info, re.M) or [0, '?'])[1]
F = set(get('flags').split()); model = f"{get('model name')}, family {get('cpu family')} model {get('model')} stepping {get('stepping')}, {os.cpu_count()} threads"
wide = {'avx512f', 'avx512bw'} <= F; vnni = {'avx512_vnni', 'avx512dq', 'avx512vl'} <= F; icl = vnni and {'avx512_vbmi2', 'avx512_bitalg', 'avx512_vpopcntdq', 'gfni', 'vaes'} <= F
kind = 'AVX-512 with all of Ice Lake' if icl else 'AVX-512 with VNNI' if vnni else 'AVX-512 without VNNI' if wide else 'no AVX-512'
L = [] if not wide or get('vendor_id') != 'GenuineIntel' else ['bmi2', 'avx512'] + (['vnni512'] if vnni else []) + (['avx512icl'] if icl else [])
print(f'::notice title=machine::{model}; {kind}; race: {" ".join(L) or "none"}')
print(subprocess.run(['lscpu'], capture_output=True, text=True).stdout)
open(os.environ.get('GITHUB_OUTPUT', '/dev/null'), 'a').write(f'list={" ".join(L)}\n')
