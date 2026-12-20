#!/bin/bash
cc -O3 -march=native -ffinite-math-only -fno-math-errno -o widec widec.c -lm || exit 1
python3 -c "import flint, numpy; print('python-flint', flint.__version__, 'numpy', numpy.__version__)" || exit 1
export TABDIR=$(mktemp -d)      # the tables stay on the node's own disk; run.py deletes them as it goes
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum widec.c tables.py run.py
python3 run.py 4 0.5 84875 90000
rmdir "$TABDIR"
echo done
