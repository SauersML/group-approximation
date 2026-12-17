#!/bin/sh
# run1.sh : compile sg.c and run all eleven tests for 3 to 6 points, at every temperature (cap 1) and at higher temperature (cap 0.5).
# Optional argument: number of climbs for 4 points (default 2000); 3 points get as many, 5 points half, 6 points a twentieth.
cd "$(dirname "$0")" || exit 1
C="${1:-2000}"
B="$(mktemp -d)"
cc -O2 -o "$B/sg" sg.c -lm || exit 1
one() { timeout 300 "$B/sg" "$@" || echo "n $1 test $2 cap $5: stopped by the clock"; }
for t in 1 2 3 4 5 6 7 8 9 10 11; do
  (
    for cap in 1 0.5; do
      [ "$t" -ne 8 ] && [ "$t" -ne 11 ] && one 3 "$t" 1 "$C" "$cap"
      one 4 "$t" 2 "$C" "$cap"
      one 5 "$t" 3 $((C / 2)) "$cap"
      one 6 "$t" 4 $((C / 20)) "$cap"
    done
  ) > "$B/out-$t.txt" 2>&1 &
done
wait
cat "$B"/out-*.txt
