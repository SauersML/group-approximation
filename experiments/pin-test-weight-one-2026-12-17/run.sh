#!/bin/sh
# run.sh : compile pintest.c and run the small cases side by side. Optional argument: seconds per case (default 240).
set -e
cd "$(dirname "$0")"
S="${1:-240}"
B="$(mktemp -d)"
cc -O2 -o "$B/pintest" pintest.c -lm
# n (points), |T|, |E|, seconds, seed
for c in "4 2 1" "5 2 1" "5 2 2" "5 3 1" "6 2 2" "6 2 3" "6 3 1" "6 3 2" "7 2 3" "7 3 2"; do
  set -- $c
  ( "$B/pintest" "$1" "$2" "$3" "$S" 11 > "$B/out-$1-$2-$3.txt" 2>&1 ) &
done
wait
cat "$B"/out-*.txt
