#!/bin/sh
# each program needs seconds and nothing but Python 3
cd "$(dirname "$0")" || exit 1
for p in solvable counting two_places formula attempts; do
  python3 -E $p.py > $p.log || exit 1
done
