# Series for the cost of an online spanning tree

Calculations for the page `research/online-spanning-tree-cost-has-an-explicit-series.md`. They are evidence, not a proof. In the programs `H = G_1 - G`, so "positive" means positive for `H`.

| file | what it does | run and output |
|---|---|---|
| `exact.py`, `series.cpp` | coefficients as exact fractions up to weight 12; in long double up to 40 (rounding noise from degree 34 on) | `run.sh`, `out-a.txt` |
| `signs.py`, `quad.cpp` | exact signs of related quantities up to weight 10; all coefficients up to weight 48 with 113-bit numbers | `run-b.sh`, `out-b.txt` |
| `flow.py` | coordinates along the best strategy | `run-c.sh`, `out-c.txt` |
| `labels.py` | coefficients for pieces of arbitrary real sizes; formulas for 3 and 4 pieces | `run-d.sh`, `out-d.txt` |
| `finite.cpp` | exact cost `C_n^P` for `n` up to 62 | `run-e.sh`, `out-e.txt` |
| `extrap.py` | extrapolation of the series from `out-b.txt` | |
| `check.py` | short independent recomputation up to weight 8, with the formulas for 2 and 3 pieces | a few seconds |

All runs were made on GitHub's machines on 17 December 2026.
