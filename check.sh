#!/bin/bash
# check.sh build|games COMP    two sources, new and base, side by side: built as a test worker builds them (make profile-build ARCH=native, nets beside the program), their benches, searches with eight threads, the speed in turns, then games with fastchess.
# Results as notices, lines joined by |
what=$1 COMP=$2; N=$(nproc 2> /dev/null || sysctl -n hw.ncpu); P=$(pwd -W 2> /dev/null || pwd); X=; [ -n "$MSYSTEM" ] && X=.exe
note() { local t=$1; shift; echo "::notice title=$t::$(printf '%s' "$*" | tr '\n' '|' | sed 's/%/%25/g')"; }
fail() { local t=$1; shift; echo "::error title=$t::$(printf '%s' "$*" | tr '\n' '|' | sed 's/%/%25/g' | cut -c1-3000)"; BAD=1; }
BAD=0
if [ $what = build ]; then
  for d in new base; do
    s=$SECONDS; (cd $d/src && CXXFLAGS=-DNNUE_EMBEDDING_OFF make -j$N profile-build ARCH=native COMP=$COMP) > $d.log 2>&1 || fail "$d does not build" "$(tail -n 25 $d.log)"
    a=$(grep -oE "^arch: '[^']*'|ARCH=[a-z0-9-]+" $d.log | grep -v native | head -n 1); b=$( (cd $d/src && ./stockfish$X bench 2>&1) | grep -E "Nodes searched|Nodes/second" | tr -s ' \n' ' ')
    note "$d built" "$a, $((SECONDS - s)) s, warnings $(grep -c 'warning:' $d.log), nets $(ls $d/src/*.nnue 2> /dev/null | wc -l | tr -d ' '), size $(wc -c < $d/src/stockfish$X | tr -d ' '), $b"
    want=2939432; [ $d = base ] && want=2753196; case "$b" in *": $want "*) ;; *) fail "$d has another bench" "$b instead of $want";; esac
  done
  o=$(cd new/src && { printf 'setoption name Threads value 8\nsetoption name Hash value 512\nposition startpos moves e2e4 e7e5\ngo movetime 6000\n'; sleep 30; printf 'position fen r1bq1rk1/pp2bppp/2n1pn2/3p4/2PP4/2N2N2/PP2BPPP/R1BQ1RK1 w - - 0 9\ngo movetime 6000\n'; sleep 12; printf 'quit\n'; } | ./stockfish$X 2>&1)
  note "eight threads" "answers $(grep -c '^bestmove' <<< "$o") of 2, nets in use $(grep -oE 'nn-[0-9a-f]{12}' <<< "$o" | sort -u | wc -l | tr -d ' '), $(grep '^info depth' <<< "$o" | tail -n 1 | cut -c1-140)"
  [ $(grep -c '^bestmove' <<< "$o") = 2 ] || fail "no answer with eight threads" "$(tail -n 12 <<< "$o")"
  r=; for i in 1 2 3 4 5; do for d in new base; do v=$( (cd $d/src && ./stockfish$X bench 256 $N 13 2>&1) | grep "Nodes/second" | tr -dc '0-9'); r="$r $d $v"; done; done
  note "speed with $N threads" "$(tr ' ' '\n' <<< "$r" | awk '/new|base/ {k = $1; next} NF {s[k] += $1; n[k]++} END {printf "new %.0f base %.0f nodes a second, new over base %+.1f per cent", s["new"] / n["new"], s["base"] / n["base"], 100 * (s["new"] / s["base"] - 1)}');$r"
else
  C=g++; [ $COMP = clang ] && C=clang++
  git clone -q --depth 1 https://github.com/Disservin/fastchess fc && make -C fc -j$N CXX=$C > fc.log 2>&1 || fail "fastchess does not build" "$(tail -n 12 fc.log)"
  f=$(ls fc/fastchess$X fc/fastchess 2> /dev/null | head -n 1)
  ./$f -engine name=new cmd=$P/new/src/stockfish$X -engine name=base cmd=$P/base/src/stockfish$X -each proto=uci tc=8+0.08 timemargin=200 option.Threads=4 option.Hash=256 -rounds 10 -games 2 -repeat -concurrency 1 -openings file=$P/tool/openings.epd format=epd order=sequential \
    -draw movenumber=34 movecount=8 score=20 -resign movecount=3 score=600 twosided=true -pgnout file=games.pgn -ratinginterval 20 > games.log 2>&1
  note "games with 4 threads, 8+0.08" "exit $?, $(grep -E '^(Games|Ptnml|Elo)' games.log | tail -n 3), finished $(grep -c '^Finished game' games.log), lost by a fault $(grep -ciE 'loses on time|disconnect|stall|illegal' games.log): $(grep -iE 'loses on time|disconnect|stall|illegal' games.log | cut -c1-120 | head -n 5)"
  [ $(grep -c '^Finished game' games.log) -ge 20 ] || fail "games stopped early" "$(tail -n 15 games.log)"
fi
exit $BAD
