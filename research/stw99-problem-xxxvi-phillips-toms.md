---
rg: 2
id: stw99-problem-xxxvi-phillips-toms
kind: claim
title: Radius of comparison of minimal Z-crossed products is half the mean dimension (STW Problem XXXVI, Phillips-Toms)
root: true
artifacts:
  - research/artifacts/stw99-dynamics-cluster-2026-08-30.md
---

**ESTABLISHED (2026-12-16)** by `stw36-radius-of-comparison-via-openai`. The equality holds for all minimal homeomorphisms, by OpenAI, [*Radius of comparison equals half the mean dimension*](https://github.com/openai/math/tree/main/preprints/Radius-of-comparison-equals-half-the-mean-dimension-September-25-2026), 25 September 2026. **What this changes for us:** the direction `>=`, for which we had looked for a counterexample, holds too. What follows was written before we knew this.

**Problem XXXVI of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(Phillips--Toms conjecture; cf. the introduction to Niu's CJM paper).
For a minimal action `α : Z ↷ X`, is
`rc(C(X) ⋊_α Z) = mdim(α)/2`?

## Attempts

* The two inequalities have completely different characters.  `≤` is
  the quantitative refinement of Elliott--Niu (`mdim = 0` ⟹
  `Z`-stable ⟹ `rc = 0`) and is the direction Niu's
  small-boundary/Rokhlin-tower technology addresses; `≥` needs
  perforation PRODUCED by mean dimension, i.e. a characteristic-class
  witness inside the crossed product, known only for the
  Giol--Kerr/Phillips--Toms skew-product families where the base
  carries explicit Chern obstructions.  The mod-`ell` coordinate
  machinery of the XXVII lane
  (`stw27-coordinate-euler-slack-obstructs-compact-dividers`) is a
  ready-made lower-bound tool: it bounds dividers, hence comparison,
  purely from coordinate multiplicity data of the towers, and a
  dynamical version (towers of the first-return maps in place of
  Villadsen branch maps) would attack `≥` beyond skew products.
* A refutation is likelier on `≥`: a minimal system of positive mean
  dimension whose return-time combinatorics scramble every coordinate
  class (an entropy-style mixing killing Chern data) would give
  `rc < mdim/2`; no such construction exists, but nothing excludes it.
* Obstruction (`rational-witnesses-miss-torsion-mean-dimension`). There are
  minimal subshifts `X ⊂ ((Pi_p)^s)^Z`, with `Pi_p` the Pontryagin surface, such
  that `mdim = 2s rho` (arbitrarily large) and the Hirshberg--Phillips rational
  `mcid <= s rho = mdim/2`. More generally, `mcid(Q) <= mean window dim_Q`. So
  both known general lower-bound mechanisms, which turn rational classes into
  non-comparison through the Chern character (`mcid_k` and the symmetric
  `mcid^gs_k`), certify at most `mdim/4` there, and at most `mdim/(2n)` over
  Dranishnikov alphabets. The step that fails is the nonzero rational cup product
  of translates. Consequence: `>=` needs torsion (mod-`p`) relative Euler classes,
  or else these explicit systems refute the conjecture.
* Within 1 on the obstruction systems (`torsion-chern-witnesses-within-one-of-phillips-toms`).
  A split torsion variant of Hirshberg--Phillips' symmetric bound needs no
  `Q` coefficients: `E = ⊕ L_j`, `c_1(L_j)^2 = 0`, and nonvanishing of
  `e_{sr}` checked mod `p`. It gives `mdim/2 - 1 <= rc <= mdim/2` on the
  minimal subshifts over `K_p^s` (quotients of Pontryagin surfaces) where
  every rational witness caps at `mdim/4`. Open: Dranishnikov alphabets whose
  mod-`p` witnesses do not come from `H^2`, and the `s = 1` case.
