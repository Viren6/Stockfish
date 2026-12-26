#!/bin/bash
# check.sh KIND PART PARTS      builds Stockfish with each patch of patches/list.txt (NAME BENCH CLASS) alone and compares the bench with the one it should have. No warning is allowed.
# KIND says what is built; PART of PARTS takes every PARTS-th patch. Ends with one line for each patch; the exit code says whether all is well.
K=$1 PART=${2:-0} PARTS=${3:-1}; T=$PWD; TREE=$T/tree; N=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4); mkdir -p $T/nets $T/w; bad=0; rows=""; errs=""
# the files of the tablebase test, once for the whole job and with repeats: GitHub sometimes answers 504
syz() { [ -d "$T/syzygy" ] || for i in 1 2 3 4 5 6; do rm -rf "$T/syz_tmp"; mkdir -p "$T/syz_tmp"; curl -sfL https://github.com/niklasf/python-chess/archive/9b9aa13f9f36d08aadfabff872882f4ab1494e95.tar.gz | tar -C "$T/syz_tmp" --strip-components=1 -xzf - 2> /dev/null && [ -s "$T/syz_tmp/KBvK.rtbw" ] && mv "$T/syz_tmp" "$T/syzygy" && break; sleep $((i * 10)); done; [ -d "$T/syzygy" ] && [ ! -d "$1/syzygy" ] && cp -r "$T/syzygy" "$1/syzygy"; }
fetch() { if command -v curl > /dev/null; then curl -sfL --max-time 300 $1 -o $2; else wget -q --timeout=300 --tries=1 $1 -O $2; fi; }
nets() { # the networks a source names, each fetched once
  for n in $(grep -ohE 'nn-[0-9a-f]{12}\.nnue' $1/src/evaluate.h | sort -u); do
    for u in https://github.com/official-stockfish/networks/raw/master https://tests.stockfishchess.org/api/nn; do [ -s $T/nets/$n ] && break; fetch $u/$n $T/nets/$n || rm -f $T/nets/$n; done
    cp $T/nets/$n $1/src/$n || return 1; done; }
b() { # NAME ARCH COMP CXX [more words for make]
  local a=$1 arch=$2 comp=$3 cxx=$4; shift 4; make clean > /dev/null 2>&1
  if CXXFLAGS="${CX--Werror}" make -j$N build ARCH=$arch COMP=$comp COMPCXX="$cxx" "$@" > build.log 2>&1; then
    if [ "$NORUN" ]; then say "$a built"; return 0; fi
    r=$(bash ../tests/signature.sh $BENCH 2>&1) && say "$a ok" || fail "$a" "$(echo "$r" | head -3 | tr '\n' ' ' | cut -c1-300)"
  else fail "$a" "$(grep -aE 'error:|Error [0-9]|undefined reference|internal compiler' build.log | head -4 | cut -c1-260 | tr '\n' '~')"; fi; }
say() { row="$row, $1"; }
fail() { row="$row, $1 FAILED"; bad=1; errs="$errs%0A$P: $1: $2"; echo "---- $P: $1 failed: $2"; tail -25 build.log 2>/dev/null; }
Q="optimize=no EXTRACXXFLAGS=-O2"      # quick: no link time optimisation
i=0; while read -r P BENCH CLASS; do [ "$P" ] || continue; [ $((i++ % PARTS)) = $PART ] || continue; [ "$ONLY" ] && [[ " $CLASS all " != *" $ONLY "* ]] && [ "$CLASS" != all ] && continue
  row=""; t0=$SECONDS; W=$T/w/$P; rm -rf "$W"; mkdir -p $W; (cd $TREE && tar --exclude=.git -cf - .) | tar -C $W -xf -; [ $P = none ] || (cd $W && if command -v patch > /dev/null; then patch -p1 -s --no-backup-if-mismatch < $T/${LISTDIR:-patches}/$P.diff; else git apply --whitespace=nowarn $T/${LISTDIR:-patches}/$P.diff; fi) || { fail patch "does not fit"; continue; }
  nets $W || { fail nets "not fetched"; continue; }; cd $W/src
  case $K in
    x86)     b bmi2 x86-64-bmi2 gcc g++ $Q; b general-64 general-64 gcc g++ $Q; b sse2 x86-64 gcc g++ $Q; b x86-32 x86-32-sse41-popcnt gcc g++ $Q; b general-32 general-32 gcc g++ $Q; NORUN=1 b avx512icl x86-64-avx512icl gcc g++ $Q; NORUN=1 b avx512 x86-64-avx512 gcc g++ $Q; NORUN=1 b avxvnni x86-64-avxvnni gcc g++ $Q ;;
    gcc)     b "${LABEL} avx2" x86-64-avx2 gcc g++ ;;
    clang)   b "${LABEL} avx2" x86-64-avx2 clang ${CXX_NAME:-clang++} ;;
    debug)   CX="-Werror -D_GLIBCXX_DEBUG" b "asserts avx2" x86-64-avx2 gcc g++ optimize=no debug=yes EXTRACXXFLAGS=-O1 ;;
    arm)     b armv8 armv8 gcc g++ $Q; b dotprod armv8-dotprod gcc g++ $Q; b "clang dotprod" armv8-dotprod clang clang++ $Q ;;
    mac)     b apple apple-silicon clang clang++ $Q ;;
    macintel) b avx2 x86-64-avx2 clang clang++ $Q; b sse41 x86-64-sse41-popcnt clang clang++ $Q ;;
    mingw)   b avx2 x86-64-avx2 mingw g++ $Q ;;
    universal) case $(uname -sm) in Darwin*) softwareupdate --install-rosetta --agree-to-license > /dev/null 2>&1
               if make -j$N macos-lipo COMP=clang > build.log 2>&1; then for x in arm64 x86_64; do r=$(EXE="arch -$x ./stockfish" bash ../tests/signature.sh $BENCH 2>&1); arch -$x ./stockfish bench 2>&1 | grep -q "Nodes searched *: $BENCH" && say "$x slice ok" || fail "$x slice" "$(echo "$r" | head -3 | tr '\n' ' ' | cut -c1-300)"; done
               else fail universal "$(grep -aE 'error:|Error [0-9]|undefined|internal compiler|Segmentation' build.log | head -4 | cut -c1-260 | tr '\n' '~')"; fi ;;
             *aarch64) CX= b universal arm64-universal gcc g++ ;; Linux*) CX= b universal x86-64-universal gcc g++ ;; *) CX= b universal x86-64-universal mingw g++ ;; esac; say "$(($(wc -c < $(ls stockfish.exe stockfish 2>/dev/null | head -1)) / 1048576)) MB" ;;
    msvc)    export MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*'
             for v in "avx2|/arch:AVX2|1" "avx512icl|/arch:AVX512 /DUSE_AVX512 /DUSE_VNNI /DUSE_AVX512ICL /DUSE_PEXT|"; do IFS='|' read -r a fl run <<< "$v"; rm -f stockfish.exe *.obj
               if cl /nologo /std:c++17 /MT /EHsc /O2 /MP /W3 /WX /permissive- /DUSE_POPCNT /DUSE_SSE2 /DUSE_SSSE3 /DUSE_SSE41 /DUSE_AVX2 $fl /Fe:stockfish.exe *.cpp nnue/*.cpp nnue/features/*.cpp syzygy/*.cpp /link /STACK:8388608 shell32.lib > build.log 2>&1; then
                 if [ "$run" ]; then r=$(EXE=./stockfish.exe bash ../tests/signature.sh $BENCH 2>&1) && say "cl $a ok" || fail "cl $a" "$(echo "$r" | head -3 | tr '\n' ' ' | cut -c1-300)"; else say "cl $a built"; fi
               else fail "cl $a" "$(grep -aE 'error|warning' build.log | head -5 | cut -c1-240 | tr '\r\n' ' ~')"; fi; done ;;
    iwyu)    if make -k -j$N analyze COMP=clang ARCH=x86-64-avx2 CXX=include-what-you-use CXXFLAGS="-stdlib=libc++ -Xiwyu --comment_style=long -Xiwyu --mapping=../.github/ci/libcxx17.imp -Xiwyu --error" > build.log 2>&1; then say "includes ok"; else fail includes "$(grep -aE 'should (add|remove) these|^#include|^- #include|^(class|struct|namespace) .*;|^- (class|struct|namespace) |: error:|Error [0-9]' build.log | grep -avE '^include-what-you-use' | awk '/should/ {h=$0; next} {if (h) {print h; h=""} print}' | head -14 | cut -c1-150 | tr '\n' '~')"; fi ;;
    vg-*|vt-*)
             command -v valgrind > /dev/null || sudo apt-get install -yq valgrind > /dev/null; o=valgrind; [[ $K = vt-* ]] && o=valgrind-thread
             case ${K#v?-} in 1) u=TestCLI,TestInvalidOptions;; 2) u=TestGo,TestInteractive;; 3) u=TestInvalidFEN,TestBenchFile,TestCastlingRightsSanitization;; *) u=TestSyzygy,TestEnPassantSanitization;; esac
             make clean > /dev/null 2>&1
             if CXXFLAGS="-O2 -fno-inline" make -j$N ARCH=x86-64-avx2 debug=yes optimize=no build > build.log 2>&1; then
               syz ../tests; if timeout 6000 python3 ../tests/instrumented.py --$o --suites $u ./stockfish > test.log 2>&1; then say "$o $u ok"; else cp test.log build.log; fail "$o $u" "$(grep -aE 'FAILED|ERROR SUMMARY|uninitialised|Invalid (read|write)|Error|assert|definitely lost' test.log | sort | uniq -c | sort -rn | head -6 | cut -c1-220 | tr '\n' '~')"; fi
             else fail "$K build" "$(grep -aE 'error' build.log | head -3 | cut -c1-200 | tr '\n' '~')"; fi ;;
    tsan|ubsan|asan|plain)
             s=; [ $K = tsan ] && s=sanitize=thread; [ $K = ubsan ] && s=sanitize=undefined; [ $K = asan ] && s=sanitize=address; o=none; [ $K = tsan ] && o=sanitizer-thread; [ $K = ubsan ] && o=sanitizer-undefined; make clean > /dev/null 2>&1
             if CXXFLAGS="-O2 -fno-inline" make -j$N ARCH=x86-64-avx2 $s debug=yes optimize=no build > build.log 2>&1; then
               syz ../tests; if timeout 1500 python3 ../tests/instrumented.py --$o ./stockfish > test.log 2>&1; then say "$K tests ok"; else cp test.log build.log; fail "$K tests" "$(grep -aE 'FAILED|WARNING|runtime error|Error|assert' test.log | sort | uniq -c | sort -rn | head -5 | cut -c1-220 | tr '\n' '~')"; fi
               if [ $K = plain ]; then for t in reprosearch perft; do [ $t = perft ] && { make clean > /dev/null 2>&1; make -j$N ARCH=x86-64-avx2 build > build.log 2>&1; }; timeout 900 bash ../tests/$t.sh > $t.log 2>&1 && say "$t ok" || { cp $t.log build.log; fail $t "$(tail -3 $t.log | tr '\n' '~' | cut -c1-200)"; }; done; fi
             else fail "$K build" "$(grep -aE 'error' build.log | head -3 | cut -c1-200 | tr '\n' '~')"; fi ;;
  esac
  cd $T; rm -rf "$W"; rows="$rows%0A$P: ${row#, } ($((SECONDS - t0)) s)"; echo "$P: ${row#, }"
done < ${LISTDIR:-patches}/list.txt
echo "::notice title=$K $LABEL $PART::${rows#%0A}"; [ "$errs" ] && echo "::error title=$K $LABEL $PART::${errs#%0A}"; exit $bad
