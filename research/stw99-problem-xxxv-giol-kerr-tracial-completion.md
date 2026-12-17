---
rg: 2
id: stw99-problem-xxxv-giol-kerr-tracial-completion
kind: claim
title: Giol-Kerr crossed products and Villadsen algebras share tracial completions (STW Problem XXXV)
root: true
artifacts:
  - research/artifacts/stw99-dynamics-cluster-2026-08-30.md
---

**ESTABLISHED (2026-12-16)** by `stw35-yes-by-the-poulsen-simplex`. **Yes.** The two kinds of algebras even share one and the same tracial completion, `giol-kerr-and-villadsen-share-one-tracial-completion`. Both kinds have uniform property `Γ`,
by A. Vaccaro ([arXiv 2604.24682](https://arxiv.org/abs/2604.24682), Theorem A). By the classification of tracially complete C\*-algebras ([arXiv 2310.20594](https://arxiv.org/abs/2310.20594), Theorem C) the completions are then
determined by the simplex of traces. For the Villadsen algebras this is the Poulsen simplex (Elliott, Li and Niu, [arXiv 2209.10649](https://arxiv.org/abs/2209.10649), Theorem 4.5). That the completion of a crossed product of Giol and Kerr is the one of an AF algebra with the same trace simplex is in print: G. A. Elliott and Z. Niu, [*Uniform measure equivalence relations, hyperfiniteness, and Cartan pairs*](https://arxiv.org/abs/2611.40364), arXiv 2611.40364, 30 November 2026, Remark 8.9. They do not say which simplex it is. What we add, and did not find in print, is that it is the
Poulsen simplex for the subshifts of Giol and Kerr as well: `shifts-with-moving-alphabet-have-poulsen-measures`. The exact words of the problem are: "Let A be a non-Z-stable crossed product from [187]. Is the tracial completion of A the same as the tracial completion of a Villadsen algebra of the first type?" A second AI agent followed every step on 17 December 2026 and found no gap: `research-reviews/stw99-problem-xxxv-giol-kerr-tracial-completion-second-reading.md`. No human expert has read it. The searches listed there found no earlier answer. What follows was written before we knew this.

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
