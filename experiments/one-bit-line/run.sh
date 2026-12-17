#!/bin/bash
# Arguments: seconds, first seed, modes separated by commas, size s of an island, number of big cells
# A mode with a 0 at its end (random0) runs with the starting value 0 for the distance, a known mistake.
set -u
secs=${1:-300}; seed=${2:-1}; modes=${3:-gap,validate,random,search,foreign}; s=${4:-3}; blocks=${5:-7}
OUT=${OUT:-/tmp/one-level}; mkdir -p "$OUT"
g++ -O2 -march=native -std=c++20 -Wall -Wno-misleading-indentation -o "$OUT/one-level" one-level.cpp || exit 3
IFS=, read -ra list <<< "$modes"
i=0
for m in "${list[@]}"; do
  start=R; [[ $m == *0 ]] && start=0
  size=$s; [[ $m == gap ]] && size=40  # R must be much larger than the 20 steps between two orders
  "$OUT/one-level" "${m%0}" $((seed + i * 1000000)) "$secs" "$size" "$blocks" "$start" > "$OUT/$i-$m.txt" 2>&1 &
  i=$((i + 1))
done
wait
for f in "$OUT"/[0-9]*.txt; do echo "=== $(basename "$f")"; head -c 9000 "$f"; echo; echo "... end:"; tail -8 "$f"; done
grep -H SUMMARY "$OUT"/[0-9]*.txt
rm -f "$OUT/one-level"
bad=0
for f in "$OUT"/[0-9]*.txt; do  # a run on purpose with the mistake does not count
  [[ $f == *0.txt ]] && continue
  grep -q "violations 0" "$f" || { echo "NOT CLEAN: $(basename "$f")"; bad=1; }
done
exit $bad
