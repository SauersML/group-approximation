---
rg: 2
id: stw99-problem-xxxv-giol-kerr-tracial-completion
kind: claim
title: Giol-Kerr crossed products and Villadsen algebras share tracial completions (STW Problem XXXV)
root: true
artifacts:
  - research/artifacts/stw99-dynamics-cluster-2026-08-30.md
---

**Note, 2026-12-16.** The algebras of both kinds have uniform property `Γ`, by Andrea Vaccaro, [*Stable rank one, tracial local homogeneity and uniform property Γ*](https://arxiv.org/abs/2604.24682), arXiv 2604.24682, April 2026, Theorem A. By the classification of Carrión, Castillejos, Evington, Gabe, Schafhauser, Tikuisis and White ([arXiv 2310.20594](https://arxiv.org/abs/2310.20594), Theorem C) their tracial completions are then determined by the simplex of traces alone. For the Villadsen algebras of the first type that are not `Z`-stable this simplex is the Poulsen simplex (Elliott, Li and Niu, [arXiv 2209.10649](https://arxiv.org/abs/2209.10649), Theorem 4.5). So it is enough to show that the ergodic measures are dense in the invariant measures of the minimal subshifts of Giol and Kerr. What follows was written before we knew this.

**Problem XXXV of Schafhauser--Tikuisis--White, arXiv:2506.10902.**  Is
the tracial completion of a non-`Z`-stable Giol--Kerr crossed product
`C(X) ⋊ Z` the tracial completion of a Villadsen algebra of the first
type?  STW also record: the GK crossed product fails strict comparison,
its inclusion fails relative Γ (nonzero mean dimension), and whether it
has (absolute) uniform Γ is open — as is whether that question equals
Problem XX.

## Attempts

* The 2026 refutation wave sharpens the stakes: Problem XX is now
  POSITIVE (Vaccaro — V1 algebras have uniform Γ), so a positive
  answer here TRANSPORTS uniform Γ to the Giol--Kerr algebras
  (`giol-kerr-uniform-gamma-via-tracial-completion`), answering STW's
  side question and separating absolute from relative Γ on a natural
  example (relative Γ fails by Lindenstrauss--Weiss mean-dimension
  obstruction).  Conversely, if GK provably lacked uniform Γ, this
  problem would be REFUTED — making it a live two-sided test.
* Both objects have Poulsen-type trace simplices fed by
  point-evaluation towers; the completion comparison reduces to
  matching the W*-bundle-free data: the simplex affinely, and the
  fibrewise completions (hyperfinite II₁ everywhere in both cases).
  What is NOT automatic is matching the metric structure the algebra
  induces on the simplex (2-norm uniformities), which is exactly where
  a Vaccaro-style tracial local homogeneity argument for GK would have
  to operate.  No such computation is in the literature; the GK side's
  natural stages are recursive subhomogeneous rather than homogeneous,
  so tracial local homogeneity is plausible but unproved.
