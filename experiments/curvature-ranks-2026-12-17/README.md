# Ranks for the curvature theorem in dimension 9

These programs belong to the last part of Section 6 in `research/curvature-tensor-identifies-closed-manifolds-proof.md`. For five pairs `(R,S)`, of weights 1 to 5, the linear system `beta(S o E - X.R) = 0` with 405 unknowns has rank 404 modulo 2147483629. So its only solutions are the multiples of `E = 1`, `X = 0`.

- `ranks_first.py`, `ranks_first.out`: the program and what it printed. `python3 ranks_first.py 9` gives the lines for dimension 9. The output also has the dimensions 10, 11 and 12, where the proof does not need them, and 4 to 8, where this test cannot succeed. In the output "PROVED" and "NOT PROVED" refer to this test only.
- `check17.py`, `check18.py`: a second computation, by one of the readers. `python3 check17.py` uses other random numbers. `python3 check18.py ranks_first.out` builds the five pairs from the formula in the proof and compares the check sums.

The entries are the first 8 bytes of a SHA-256, read as a number with the first byte leading (big endian), modulo 2147483629.

Needed: Python 3 and numpy. All programs were written by AI agents.
