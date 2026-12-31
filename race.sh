#!/bin/bash
# race.sh NAME [BASE]      speed of one patch (races/NAME.diff) against its base (Stockfish main, or main with races/BASE.diff): trained builds of both with the same compiler, three trainings each,
# all processors busy, each of them running both programs in turn. Prints the mean speedup with its 95 % range over all trainings and processors.
NAME=$1 BASE=$2 SETS=${SETS:-3} ROUNDS=${ROUNDS:-12} DEPTH=${DEPTH:-13}; T=$PWD; N=${PROCS:-$(nproc 2>/dev/null || sysctl -n hw.ncpu)}; mkdir -p $T/bin $T/out
case "$(uname -m)" in x86_64) ARCH=x86-64-bmi2;; esac; ARCH=${ARCH:-native} COMP=${COMP:-gcc}; case "$(uname -s)" in Darwin) COMP=clang;; esac
side() { mkdir -p $T/w/$1; (cd $T/tree && tar --exclude=.git -cf - .) | tar -C $T/w/$1 -xf -; [ -z "$2" ] || (cd $T/w/$1 && patch -p1 -s --no-backup-if-mismatch < $T/races/$2.diff) || exit 1; }
nets() { local n; for n in $(grep -ohE 'nn-[0-9a-f]{12}\.nnue' $T/w/$1/src/evaluate.h | sort -u); do [ -s $T/nets/$n ] || for u in https://github.com/official-stockfish/networks/raw/master https://tests.stockfishchess.org/api/nn; do
  curl -sfL --max-time 600 $u/$n -o $T/nets/$n && [ -s $T/nets/$n ] && break; done; cp $T/nets/$n $T/w/$1/src/ || exit 1; done; }
mkdir -p $T/nets; side a "$BASE"; side b "$NAME"; nets a; nets b; TRAIN=("bench 16 1 13" "bench 16 1 12" "bench 32 1 11")
for ((s = 0; s < SETS; s++)); do for x in a b; do cd $T/w/$x/src || exit 1; make clean > /dev/null 2>&1
  make -j$N profile-build ARCH=$ARCH COMP=$COMP PGOBENCH="./stockfish ${TRAIN[s % 3]}" > $T/out/build_$x$s.log 2>&1 || { tail -20 $T/out/build_$x$s.log; echo "::error title=$NAME::$x$s does not build"; exit 1; }
  mv stockfish $T/bin/$x$s; done; done; cd $T
cpu=$(sed -n 's/^model name[^:]*: //p' /proc/cpuinfo 2>/dev/null | head -1); [ "$cpu" ] || cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null || lscpu | sed -n 's/^Model name: *//p' | head -1); info=$(./bin/b0 compiler | tr -s ' ' | tr '\n' ' ')
pin() { local c=$1; shift; if command -v taskset > /dev/null; then taskset -c $c "$@"; else "$@"; fi; }
one() { pin $1 ./bin/$2 bench 16 1 100000 $T/races/pos.epd nodes 2>&1 | awk '/^Nodes searched/{n=$NF} /^Nodes\/second/{print n, $NF}'; }
for ((c = 0; c < N; c++)); do (for ((r = 0; r < ROUNDS; r++)); do for ((s = 0; s < SETS; s++)); do if (((r + c + s) % 2)); then o="a b"; else o="b a"; fi; for x in $o; do echo "$c $s $r $x $(one $c $x$s)"; done; done; done) > out/run_$c.txt & done; wait
cat out/run_*.txt | python3 -c '
import sys, math
D = {}; nodes = {"a": set(), "b": set()}
for l in sys.stdin:
    w = l.split()
    if len(w) == 6: D.setdefault((w[0], w[1]), {}).setdefault(w[2], {})[w[3]] = float(w[5]); nodes[w[3]].add(w[4])
def med(v): v = sorted(v); n = len(v); return (v[n // 2] + v[(n - 1) // 2]) / 2
r = {k: med([math.log(p["b"] / p["a"]) for p in x.values() if len(p) == 2]) for k, x in D.items()}      # median of the pairs of one processor and training
S = sorted({k[1] for k in r}); m = [sum(v for k, v in r.items() if k[1] == s) / sum(1 for k in r if k[1] == s) for s in S]; v = list(r.values()); a = sum(v) / len(v)
e1 = math.sqrt(sum((x - a)**2 for x in v) / max(1, len(v) - 1) / len(v)); e2 = math.sqrt(sum((x - a)**2 for x in m) / max(1, len(m) - 1) / len(m)) if len(m) > 1 else 0
nps = med([p["a"] for x in D.values() for p in x.values() if "a" in p])
print("%+.2f %% +- %.2f (95 %%; between trainings +- %.2f), trainings %s, base %d nps with all processors busy, %s" % (100 * (math.exp(a) - 1), 196 * e1, 196 * e2, " ".join("%+.2f" % (100 * (math.exp(x) - 1)) for x in m), nps, "same nodes" if nodes["a"] == nodes["b"] and len(nodes["a"]) == 1 else "NODES DIFFER %s %s" % (sorted(nodes["a"])[:3], sorted(nodes["b"])[:3])))' > out/result.txt 2>&1
echo "::notice title=$NAME${BASE:+ on $BASE}::$cpu, $N processors | $info| $(cat out/result.txt)"
