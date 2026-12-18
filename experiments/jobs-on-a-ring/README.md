# Jobs on a ring

Programs for `research/jobs-that-pass-empty-places-have-a-concave-lap-time.md` and its proof page, by an AI agent, 18 December 2026. They need Python 3 and nothing else, and run in seconds: `sh run_all.sh`. The reader of the pages wrote programs of its own and has not read these. The tests support the proofs; they replace none.

| program | what it checks | numbers |
|---|---|---|
| `solvable.py` | part 1: the weight of the row at rest, the relation (R); concave, falling, convex | exact fractions |
| `counting.py` | part 1: the three counts (1), (2), (3) of the proof page; what is left if a waiting job is taken out | exact fractions |
| `two_places.py` | part 2: the row at rest, the formula, and "exactly if `D >= c`" | exact fractions |
| `formula.py` | part 3: the formula with parked cars, for four laws of lengths | exact fractions |
| `attempts.py` | the numbers under "What was tried"; no proof | floating point |

`ring_rows.py` has the moves and the row at rest for the others. The outputs are in the files `.log`.
