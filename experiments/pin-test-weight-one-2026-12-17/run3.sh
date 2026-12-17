#!/bin/sh
# run3.sh : compile stable.c and run small networks side by side. Optional argument: seconds per case (default 240).
set -e
cd "$(dirname "$0")"
S="${1:-240}"
B="$(mktemp -d)"
cc -O2 -o "$B/stable" stable.c -lm
for c in "2 2" "3 3" "4 3" "5 3" "3 4" "4 4" "5 4" "6 4"; do
  set -- $c
  ( "$B/stable" "$1" "$2" "$S" 11 > "$B/out-$1-$2.txt" 2>&1 ) &
done
wait
cat "$B"/out-*.txt
