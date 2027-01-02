# Critical percolation on the cubic lattice: the one-arm probability decays polynomially

Open each edge of the cubic lattice Z^3 independently with probability p, and
let p_c be the infimum of the p at which the origin lies in an infinite open
cluster with positive probability. At p = p_c the probability that the origin
is joined to a point at sup-distance n is at most C n^(-a) for some a > 0.

As a consequence, for p >= p_c the probability that the origin lies in an
infinite cluster is at most C (p - p_c)^b for some b > 0; so there is no
infinite cluster at p_c. The exponents are not
computed, and site percolation and dimensions above 3 are not covered.

**This is not a new theorem.** D. Demin posted a proof for all d >= 3, bond and
site, with a Lean 4.36 formalization (Zenodo 25143778 and 25150724, December
2026). Yu Feng posted a proof for bond percolation, d >= 3 (arXiv:2612.24674,
December 2026). This package is a second formalization, made after both. It
follows Feng's paper. We did not build or check Demin's Lean code, and no code
of it is used here.

* **Main theorems.** `PercolationDecay.critical_bond_one_arm_polynomial_decay` and
  `PercolationDecay.critical_bond_percolation_probability_le_power`. The third
  compared theorem, `PercolationDecay.bond_critical_point_nontrivial`, says 0 < p_c < 1.
  It is classical.

## The idea

1. If the one-arm probability does not decay like a power of n, then at some
   large scales it changes very slowly with n.
2. At such a scale the arms from many points along a line are nearly
   uncorrelated, so with high probability one of them reaches a given face of a
   box.
3. A path comparison (Feng) turns this into the following: a cluster that
   enters a box is very likely to meet a prescribed set nearby. It rests on the
   van den Berg-Haggstrom-Kahn inequality and on an averaging over colourings
   of the clusters.
4. These two estimates are what OpenAI's block exploration needs. Both survive
   lowering p a little. So there would be an infinite cluster below p_c.

## What this builds on

* The model, the symmetries, the block exploration and the planar contour
  argument are from OpenAI's Lean proof that critical percolation on Z^3 has no
  infinite cluster (github.com/openai/math, commit a2bbc6fd79, Apache-2.0),
  ported to Mathlib 4.37.0 and changed. Its part that builds the seed estimates
  is replaced.
* The route to the estimates is Yu Feng's.
* The correlation inequality is due to J. van den Berg, O. Haggstrom and
  J. Kahn; the Harris-FKG inequality is in Mathlib.

Lean 4.37.0 and Mathlib 4.37.0. AI agents, directed by Sauers, wrote this
formalization and text. No human expert has checked it.
