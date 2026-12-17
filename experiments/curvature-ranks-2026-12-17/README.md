# Ranks for the curvature theorem in the dimensions 5 to 9

## Dimension 9

These programs belong to the last part of Section 6 in `research/curvature-tensor-identifies-closed-manifolds-proof.md`. For five pairs `(R,S)`, of weights 1 to 5, the linear system `beta(S o E - X.R) = 0` with 405 unknowns has rank 404 modulo 2147483629. So its only solutions are the multiples of `E = 1`, `X = 0`.

- `ranks_first.py`, `ranks_first.out`: the program and what it printed. `python3 ranks_first.py 9` gives the lines for dimension 9. The output also has the dimensions 10, 11 and 12, where the proof does not need them, and 4 to 8, where this test cannot succeed. In the output "PROVED" and "NOT PROVED" refer to this test only.
- `check17.py`, `check18.py`: a second computation, by one of the readers. `python3 check17.py` uses other random numbers. `python3 check18.py ranks_first.out` builds the five pairs from the formula in the proof and compares the check sums.

The entries are the first 8 bytes of a SHA-256, read as a number with the first byte leading (big endian), modulo 2147483629.

## Dimensions 5 to 8

These programs belong to `research/generic-bianchi-rigidity-in-dimensions-5-to-8-proof.md`, Section 6.

- `rank_small.py`, `rank_small.out` (modulo 2147483629, about 20 seconds). `python3 rank_small.py 7` and `python3 rank_small.py 8`: `E = 0` in the dimensions 7 and 8. `python3 rank_small.py rest`: everything with `E ≠ 0` in the dimensions 5 and 6. `python3 rank_small.py 4` is a control that must fail.
- `rank_large.py`, `rank_large.out` (modulo 251, about 15 minutes on 4 cores). `python3 rank_large.py six` and `python3 rank_large.py five`: `E = 0` in the dimensions 6 and 5; success is the word COMPLETE. `python3 rank_large.py control` must fail.

Check sums (SHA-256, first 12 digits) of the texts that the reader called correct: `rank_small.py` 6043eaeceeaa, `rank_large.py` e8568825d3d0. For the runs, doubled blank lines had been reduced to one (69b544fdddc6, 7d71334000e1); the syntax trees are the same. From the outputs the lines about the machine were taken out.

Needed: Python 3 and numpy. All programs were written by AI agents.
