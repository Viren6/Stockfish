#!/usr/bin/env python3
"""machine.py N      Says which x86 processor this is; writes go=yes for the next steps. Of the most frequent type only the first four jobs race."""
import os, re, sys
info = open('/proc/cpuinfo').read(); get = lambda k: (re.search(rf'^{k}\s*:\s*(.*)$', info, re.M) or [0, '?'])[1]; m = get('model name'); n = int(sys.argv[1]); go = 'EPYC 9V74' not in m or n <= 4
print(f'::notice title=machine::{m}, family {get("cpu family")} model {get("model")} stepping {get("stepping")}, {os.cpu_count()} threads; {"race" if go else "enough of these"}')
open(os.environ.get('GITHUB_OUTPUT', '/dev/null'), 'a').write(f'go={"yes" if go else "no"}\n')
