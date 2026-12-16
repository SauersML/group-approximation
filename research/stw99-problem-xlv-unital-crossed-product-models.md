---
rg: 2
id: stw99-problem-xlv-unital-crossed-product-models
kind: claim
title: Characterise unital classifiable transformation-group algebras (STW Problem XLV)
root: true
artifacts:
  - research/artifacts/stw99-presentations-cartan-cluster-2026-08-30.md
---

**Note, 2026-12-16.** The Jiang–Su algebra is `C(X) ⋊ G` for a countable torsion-free amenable group `G` with the homology of a point, by Jakub Curda, Shanshan Hua and Raz Slutsky, [*C\*-algebras constructed using acyclic groups*](https://arxiv.org/abs/2611.21817), arXiv 2611.21817, 16 November 2026, Theorem B. The paper points out what follows: if a minimal free action of an amenable group gives a crossed product with the right K-theory and traces, one can take the product with this model of `Z` and has a classifiable one. So only the invariant is left to realise. With non-amenable `G` and amenable actions, `O_∞` is a commutative crossed product too (Theorem F there). A characterisation is not known. What follows was written before we knew this.

**Problem XLV of Schafhauser--Tikuisis--White, arXiv:2506.10902.**
When is a unital classifiable C\*-algebra of the form `C(X) ⋊ G`, `G`
amenable acting on a compact Hausdorff space?

## Attempts

* Unlike XLIV, genuine obstructions exist and the answer is a
  characterisation: for `G = Z`, Pimsner--Voiculescu forces
  `[1_A] ∈ K_0` to lie in the image of `1 − α_*`-coinvariant classes
  from `C(X)`, and minimal `Z`-actions put `[1]` into the positive
  part of a dimension-group quotient — e.g. unital algebras whose
  `K_0` positive cone is too rigid (finite-rank torsion-free with
  `[1]` extremal-ish) cannot be minimal `Z`-crossed products.  The
  problem is to make the known necessary conditions (existence of a
  `G`-shaped exhaustion of `(K_0, [1], T, ρ)`) sufficient; every
  sufficiency technique on record is the XLIII/XLIV range machinery,
  so this node rises and falls with those.
