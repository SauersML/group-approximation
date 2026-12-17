#!/bin/sh
# run2.sh : compile nodes.c and run small networks side by side. Optional argument: seconds per case (default 400).
set -e
cd "$(dirname "$0")"
S="${1:-400}"
B="$(mktemp -d)"
cc -O2 -o "$B/nodes" nodes.c -lm
for c in "3 3" "4 3" "5 3" "6 3" "4 4" "5 4" "6 4" "8 4"; do
  set -- $c
  ( "$B/nodes" "$1" "$2" "$S" 11 > "$B/out-$1-$2.txt" 2>&1 ) &
done
wait
cat "$B"/out-*.txt
