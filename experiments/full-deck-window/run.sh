#!/bin/bash
# bash run.sh test   the seven cases with a known simulation, then degree 16 as a whole
# bash run.sh param  looks for parameters for the degrees 5 to 64 and writes $OUT/parameters.txt; decides nothing
# bash run.sh run    the run that counts: reads parameters.txt in this folder, chooses nothing
set -euo pipefail
OUT=${OUT:-$PWD/out}; mkdir -p "$OUT"
sha256sum cert_run.c cert_window.h cert_try.c run.sh what-the-run-has-to-show.md | tee "$OUT/hashes.txt"
gcc -O2 -frounding-math -o "$OUT/cert_run" cert_run.c -lm
case "$1" in
test)
  gcc -O2 -frounding-math -o "$OUT/cert_try" cert_try.c -lm
  "$OUT/cert_try"
  "$OUT/cert_run" param "$OUT/p16.txt" 16
  "$OUT/cert_run" run "$OUT/p16.txt" ;;
param)
  "$OUT/cert_run" param "$OUT/parameters.txt" $(seq 5 64)
  sha256sum "$OUT/parameters.txt" ;;
run)
  sha256sum parameters.txt
  "$OUT/cert_run" run parameters.txt | tee "$OUT/result.txt"
  yes=$(grep -c '^d .* passes ' "$OUT/result.txt" || true)
  echo "$yes of 60 degrees pass"
  if [ "$yes" = 60 ]; then echo "THE RUN PASSES"; else echo "THE RUN FAILS"; exit 1; fi ;;
*) echo "test, param or run"; exit 2 ;;
esac
