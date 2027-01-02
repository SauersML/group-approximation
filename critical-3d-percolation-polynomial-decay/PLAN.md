# Plan

Compared theorems: the power bound for theta above p_c, and polynomial decay of the critical one-arm probability, bond
percolation on Z^3 (`PercolationDecay.critical_bond_one_arm_polynomial_decay`).

Route: Yu Feng, arXiv:2612.24674, on top of OpenAI's block exploration.

* `Path/`: finite networks; van den Berg-Haggstrom-Kahn; the cube root bound
  for colour-weighted percolation; a random open path; the path comparison
  `P(o<->A, o</->T) <= c P(o<->A)` if every path from `o` to `A` misses `T` with
  probability at most `c^3`.
* `Scale/`: arm events and symmetries; a covering argument giving regular
  scales; the second moment; the two estimates of the exploration.
* `Z3/`: from github.com/openai/math, commit a2bbc6fd79: model, symmetries,
  relay geometry, block exploration, planar contour argument. The seed and
  sprinkling part of that proof is replaced by `Scale/`.

Nearest earlier work: Demin, Zenodo 25143778 and Lean code in Zenodo 25150724
(a different path inequality, bond and site, all d >= 3, Lean 4.36; not built
or checked by us); Feng (paper, no Lean found); Kozma-Nitzan arXiv:2401.12397.
