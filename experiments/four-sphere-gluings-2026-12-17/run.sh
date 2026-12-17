#!/bin/bash
# run.sh SECONDS TRIES COSETS SEED TOTAL : four searches side by side, then every gluing with trivial group is triangulated,
# checked with Regina, simplified, and tested for a handle decomposition without 1- or 3-handles.
set -u
SECS=${1:-240}; TRIES=${2:-4}; LIM=${3:-20000}; S=${4:-100}; TOTAL=${5:-600}
g++ -O2 -std=c++17 -o ./fam fam.cpp || exit 1
g++ -O2 -std=c++17 -o ./morse morse.cpp || exit 1
pip install -q regina || exit 1
for i in 1 2 3 4; do ./fam $((S+i)) $SECS $TRIES $LIM > "$OUT/f$i.txt" 2>&1 & done
wait
for i in 1 2 3 4; do echo "== $i"; grep -A40 "^done:" "$OUT/f$i.txt"; done
grep -h UNKNOWN "$OUT"/f?.txt | cut -c1-200 | head -8
pick() { awk -v w="$1" '/^CONF/{p=($2==w)} /^(CONF|  (bar|crossed|caps))/{if(p)print}' "$OUT"/f?.txt; }
pick trivial > hits.txt; T=$(grep -c CONF hits.txt); pick unknown >> hits.txt; cp hits.txt "$OUT/hits.txt"
echo "trivial groups written: $T; all gluings to build: $(grep -c CONF hits.txt)"; head -40 hits.txt
for i in 0 1 2 3; do python3 -u job2.py hits.txt $i 4 60 $TOTAL > "$OUT/t$i.txt" 2>&1 & done
wait
cat "$OUT"/t?.txt | cut -c1-1500
