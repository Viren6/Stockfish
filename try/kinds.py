# kinds.txt -> the matrix of try.yml: which system runs which kind of check
import json
I = 'ghcr.io/official-stockfish/compiler-images:'
M = dict(msvc=dict(o='windows-latest'), mac=dict(o='macos-15'), macintel=dict(o='macos-15-intel'), arm=dict(o='ubuntu-24.04-arm'), iwyu=dict(o='ubuntu-latest', c=I + 'iwyu-17'),
         universal=dict(k='universal'), universalarm=dict(k='universal', o='ubuntu-24.04-arm'), universalmac=dict(k='universal', o='macos-15'))
r = []; w = 'no'
for k in open('try/kinds.txt').read().split():
    if k == 'mingw': w = 'yes'; continue
    if k[:4] in ('gcc-', 'clan') and '-' in k: x = dict(k=k.split('-')[0], o='ubuntu-latest', c=I + k, l=k)      # gcc-10, clang-23
    else: x = {**dict(o='ubuntu-24.04', k=k), **M.get(k, {})}
    # vg-1 .. vg-4 and vt-1 .. vt-4: the four parts of the suites 'valgrind' and 'valgrind-thread' of Stockfish's sanitizers.yml
    if k == 'clang-23': x['x'] = 'clang++-23'
    x['n'] = k; x.setdefault('c', ''); x.setdefault('l', ''); r.append(x)
print('m=' + json.dumps(r)); print('w=' + w)
