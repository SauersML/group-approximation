# Computations for the curvature question in dimension 4

These programs belong to `research/artifacts/drafts-1217/neighbourhoods-in-dimension-four-draft.md`. That draft is a plan with open points, not a proof. Needed: Python 3 and numpy; `ample_ranks.py` needs only Python. All programs were written by AI agents.

## With results

- `ample_ranks.py`, `ample_ranks.out` (exact, modulo 1000003, a few seconds). The ranks used in the count for Proposition 2''', for three random triples of directions. The number expected by hand stands in brackets. All agree.
- `layer_hull.py`, `layer_hull.out` (`python3 layer_hull.py 5`, floating point). For five random jets of the curvature: can the state of a jump be a mixture of states without a jump? For the seeds 1 and 4 a positive definite form excludes it, for 0, 2 and 3 there is none.
- `layer_sign.py`, `layer_sign.out` (`python3 layer_sign.py 0 60`, floating point, 60 random jets, uses `layer_hull.py`). The same for a small jump, with its first two terms. ALLOWED in 56 cases. The last line of the output counts 4 cases as BARRIER, but only three are certified (seeds 1, 4 and 45). Seed 57 has a certificate that is not good enough (-4.6e-04) and does not count.
- `crossing.py`, `crossing.out` (`python3 crossing.py 1`, then 2). For 900 random 1-jets at a self-crossing the determinant of (I2) never has one sign.
- `crossing2.py`, `crossing2.out` (uses `crossing.py`). The 1-jets constructed in the draft: one sign on grids of 4096 and 64000 covectors for four choices with L >= 100, both signs for L = 0 and L = -100, as predicted. A grid is not a proof.
- `flat_four_node.py` with `flat_four_singles.out`, `flat_four_pencil.out`, `flat_four_control.out` (modulo 251). The rank of the matrix with 360 columns of Section 4 is 360 for random tensors. For pencils of two tensors the certificate failed in every degree that was tried; the control with a single tensor succeeds, as it must.
- `sample_flat.py`, `sample_flat.out` (`python3 sample_flat.py 5 1`: five seconds for each of the three fields, seed 1; so the number of samples depends on the machine). Of 3500 random tensors over the fields with 5, 7 and 11 elements 58, 9 and 4 are bad.

`flat_four_node.py` and `sample_flat.py` import `rank_large.py` from `experiments/curvature-ranks-2026-12-17/`.

## Not run yet

A result will be added here, whatever it is.

- `ample_one.py`: case (1) for Proposition 2'''. Wanted: the word ONTO for "generic" with dim 5. The two lines "control" must say "not onto". If one of them says ONTO, the run says nothing.
- `slice_lines.py`: a first test of (I1') for generic tensors. Wanted: NO BAD POINT for the slices. The line "control" starts at a bad tensor, so it must say "bad points" and "gcd at 0 is 0". If it finds none, the run says nothing.
- `conormal.py`: random bad tensors over a small field, the codimension of the bad set there, and the number of directions with a thick slice (Lemma 7'). `python3 conormal.py 7 240` and `python3 conormal.py 11 540`; the second number is the time in seconds.

## Texts and outputs

In the copies of `layer_hull.py`, `crossing.py`, `crossing2.py` and `sample_flat.py` that ran, comments of functions were empty and doubled blank lines were reduced to one; nothing else is different. `layer_sign.py` was packed in the same way, but no check sum of its copy was kept. From the outputs the lines about the machine were taken out. SHA-256, first 12 digits:

- `ample_one.py` ccfd2ff8b265
- `ample_ranks.py` 4fafc05df78a
- `conormal.py` 3fcb5a2db9e3
- `crossing.py` 0afec8da9257
- `crossing2.py` 4549416d8bc8
- `flat_four_node.py` ec6b178db7ef
- `layer_hull.py` 35d38c11ae8b
- `layer_sign.py` d54c75eb4025
- `sample_flat.py` 1cb7d3c1d0e5
- `slice_lines.py` b6d01142f306
