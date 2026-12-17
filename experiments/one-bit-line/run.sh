#!/bin/bash
# Arguments: seconds, first seed, modes separated by commas, size s of an island, number of big cells
set -u
secs=${1:-600}; seed=${2:-1}; modes=${3:-validate,random,search,foreign}; s=${4:-3}; blocks=${5:-7}
OUT=${OUT:-/tmp/one-level}; mkdir -p "$OUT"
g++ -O2 -march=native -std=c++20 -Wall -Wno-misleading-indentation -o "$OUT/one-level" one-level.cpp || exit 3
IFS=, read -ra list <<< "$modes"
i=0
for m in "${list[@]}"; do
  "$OUT/one-level" "$m" $((seed + i * 1000000)) "$secs" "$s" "$blocks" > "$OUT/$i-$m.txt" 2>&1 &
  i=$((i + 1))
done
wait
for f in "$OUT"/[0-9]*.txt; do echo "=== $(basename "$f")"; head -c 12000 "$f"; echo; echo "... end:"; tail -7 "$f"; done
grep -h SUMMARY "$OUT"/[0-9]*.txt
rm -f "$OUT/one-level"
! grep -q "violations [1-9]" "$OUT"/[0-9]*.txt
