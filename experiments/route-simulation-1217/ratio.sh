#!/bin/bash
# ratio.sh PART PARTS      second test: start from a line, new maps (numbers from 100000 on), evaluated by ratio.py
# One file for each task in $OUT; it appears only when the task is complete.
set -u
export LC_ALL=C OUT="${OUT:-$PWD/out}"
cd "$(dirname "$0")" && mkdir -p "$OUT" || exit 1
export WORK="$(mktemp -d)"
g++ -O3 -march=native -std=c++17 -Wall routes.cpp -o "$WORK/routes" || exit 1
one() {                                       # N MAPS FIRST
  "$WORK/routes" line "$1" "$2" "$3" > "$WORK/$1-$3" && gzip -c "$WORK/$1-$3" > "$WORK/$1-$3.gz" && mv "$WORK/$1-$3.gz" "$OUT/ratio-$1-$3.txt.gz" || echo "FAILED $1 $3"
}
export -f one
tasks() {                                     # N MAPS in all, MAPS for one task
  for ((k = 0; k < $2; k += $3)); do echo "$1 $3 $((100000 + k))"; done
}
mine() { awk -v i="$1" -v k="$2" 'NR % k == i % k'; }
tasks 16384 120 2 | mine "${1:-1}" "${2:-1}" | xargs -P 2 -L 1 bash -c 'one $0 $1 $2'      # 5 GB each
{ tasks 8192 200 5; tasks 4096 400 20; tasks 2048 1000 50; tasks 1024 1000 100; tasks 512 1000 100; } | mine "${1:-1}" "${2:-1}" | xargs -P 4 -L 1 bash -c 'one $0 $1 $2'
/bin/ls "$OUT" | grep -c '^ratio-'
