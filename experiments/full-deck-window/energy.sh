#!/bin/bash
# bash energy.sh   prints the energy bounds of addition-2.md for all lines of parameters.txt into $OUT/energy.txt; decides nothing
set -euo pipefail
OUT=${OUT:-$PWD/out}; mkdir -p "$OUT"
sha256sum cert_energy.c cert_run.c cert_window.h parameters.txt | tee "$OUT/hashes.txt"
gcc -O2 -frounding-math -o "$OUT/cert_energy" cert_energy.c -lm
"$OUT/cert_energy" parameters.txt > "$OUT/energy.txt"
grep '^d ' "$OUT/energy.txt"; tail -n 1 "$OUT/energy.txt"; sha256sum "$OUT/energy.txt"
