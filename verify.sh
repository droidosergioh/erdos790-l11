#!/bin/bash
# Rebuilds the programs and repeats the checks of the paper. Needs Linux, g++ with OpenMP and C++20, python3.
# ./verify.sh        proof, controls and two independent programs
# ./verify.sh full   also the two slower independent programs (about 15 minutes in all on 4 cores)
FULL="${1:-}"; set -eu; cd "$(dirname "$0")"; B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
fail(){ echo "FAILED: $1"; exit 1; }
O="-O3 -march=native -fopenmp"
g++ -std=c++17 -w $O levels.cpp -o $B/levels; g++ -std=c++17 -w $O independent/fifth.cpp -o $B/fifth; g++ -std=c++20 -w -O3 independent/fourth.cpp -o $B/fourth
echo "== direct checks of the listed sets"; python3 -I extend.py
python3 -I search16/check.py search16/sets16.txt | tee $B/o; grep -q '^96 sets' $B/o || fail "sets of size 16"
echo "== main proof: nothing may be reported"
for a in "3 4" "4 7" "5 11"; do $B/levels $a > $B/o; grep RESULT $B/o; grep -q "isolated solutions=0, families=0" $B/o || fail "levels $a"; done
echo "== controls: known sets, each found from every starting subset"
$B/levels 4 6 pairs > $B/p46; $B/levels 5 10 pairs > $B/p510; grep -h RESULT $B/p46 $B/p510
diff <(grep '^  ' $B/p510) <(grep '^  ' run_5_10.txt) && echo "the 34 sets agree with run_5_10.txt" || fail "34 sets"
python3 -I pairs.py 4 brute/bad_4_6_box40.txt $B/p46 | tee $B/t; python3 -I pairs.py 5 brute/bad_5_10_box20.txt $B/p510 | tee -a $B/t
[ "$(grep -c 'MISSED 0 extra 0' $B/t)" = 2 ] || fail "completeness on known sets"
python3 -I brute/compare.py
echo "== fifth program"; for a in "4 6 8" "4 7 0" "5 10 34" "5 11 0"; do set -- $a; $B/fifth $1 $2 | tail -1 | tee $B/o; grep -qx "DONE count=$3" $B/o || fail "fifth $1 $2"; done
echo "== fourth program"; $B/fourth control | tee $B/o; grep -q "missing=0 extra=0" $B/o || fail "fourth control"
$B/fourth prove | tee $B/o; grep -q "roots=3522 .*witness none" $B/o || fail fourth
if [ "$FULL" = full ]; then
  g++ -w $O independent/third.cpp -o $B/third; g++ -w -O3 -march=native independent/second.cpp -o $B/second
  echo "== third program"; $B/third 5 11 2>&1 | tee $B/o | grep isolated; grep -q "isolated 0 families 0" $B/o || fail third
  echo "== second program, 80 parts"
  { for o in 0 1; do for p in $(seq 0 37); do echo "$o $p 38"; done; done; for o in 2 3 4 5; do echo "$o 0 1"; done; } | xargs -P "$(nproc)" -L 1 $B/second 5 11 > $B/s
  [ "$(grep -c '^RESULT.*sols=0 fams=0' $B/s)" = 80 ] && echo "80 of 80 parts: nothing found" || fail second
fi
echo "ALL CHECKS PASSED"
