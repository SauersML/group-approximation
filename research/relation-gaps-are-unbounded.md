---
rg: 2
id: relation-gaps-are-unbounded
kind: claim
root: true
title: For every g some finite presentation of a group has relation gap at least g
distinct_from:
  relation-gap-exists-for-finite-presentations: that is the existence of a gap of size one, which is known; this asks for arbitrarily large gaps.
---

For a finite presentation `F/R` let `d_F(R)` be the least number of normal generators of `R`, and `d(R_ab)` the
least number of generators of the relation module `R/[R,R]`.

**OPEN.** For every `g` there is a finite presentation with `d_F(R) - d(R_ab) >= g`.

**Status (2026-12-16).** Nobody in this project is working on this now. The failed attempts are recorded below. Searches of the graph (2026-12-15), arXiv and the web found no proof and no refutation, and no
finite presentation with a proven gap of 2. They were not exhaustive. For finitely generated groups that are
not finitely presented the gap can be infinite (Bestvina--Brady).

**Known.**
- Gaps of at least 1: `relation-gap-exists-for-finite-presentations`.
- Candidates with `n` free factors. For `*_i (C_(r_i) x Z)` with pairwise coprime `r_i` the relation module needs at
  most `n + 1` generators, against `2n` evident relators (Gruenberg--Linnell; explicit generators in W. H. Mannan,
  arXiv:2308.12930, Theorem 2.2). Bridson--Tweedale, arXiv:math/0607671, have similar free products with
  expected gap `n - 1`.
- Candidates with `H_1 = Z`. Ivanov's amalgams of `n` copies of `Gamma` along `<t>` have `n + 1` generators and `2n`
  evident relators, and a proven gap (arXiv:2612.00660, Theorem 3.6).
- Torsion-free candidates: `leary-groups-on-three-consecutive-heights-have-gd-2`.

## Attempts

All by op-twodim, 2026-12-15. The arguments below are sketches and were not reviewed.

1. **Representation varieties cannot see a gap.** If `K` is a finite 2-complex with group `G`, every component of
   `Hom(G, GL_d(k))` has dimension at least `d^2 (1 - chi(K))`, and this bound adds up over free products. So a
   representation with a smaller local dimension would give a linear lower bound.
   - *Where it breaks.* The local dimension at `rho` is at least `dim Z^1(G; ad rho) - dim H^2(G; ad rho)`. If `X` is a
     finite D(2) complex with group `G`, that number is at least `d^2 (1 - chi(X))`. So the bound never beats
     what the relation module already gives.
   - *What would revive it.* A global argument, such as the degree of a word map on a compact group.
2. **Normal rank of perfect quotients.** Map `F` onto a group `M` so that `R` also maps onto `M`. Then `d_F(R)` is at
   least the normal rank of `M`. If `M` is a free product of many left-orderable perfect groups, a positive
   answer to Chen--Lodha, Question 1.2 (`left-orderable-free-products-of-n-factors-have-normal-rank-n`), would
   make this large, and the relation module does not see perfect groups.
   - *Where it breaks.* If `R` lies in the normal closure of `c` elements of `F`, then `M` has normal rank at
     most `c`. In all the known gap groups `R` lies in the normal closure of `c = d(R_ab)` elements: `x` in
     arXiv:2610.23637, `h` in arXiv:2612.00660, and one such element per factor in free products. So this method
     gives nothing there. In general `c` is at most the number of generators, so for the groups `G_L(S)` with `L`
     fixed the bound does not grow with `S`.
   - *What would revive it.* A finite presentation with cyclic relation module, or few module generators,
     whose `R` is not contained in the normal closure of that many elements.
3. **The tower obstruction gives one.** OpenAI's Corollary 2.3 and Howie's theorem both start from a 2-complex
   with vanishing `H_2`, with coefficients in a local system or in `Z`. They show that one more relator is needed.
   - *Where it breaks.* With `g >= 1` surplus relators the twisted `H_2` has dimension at least `g`, and it grows in the
     finite pieces of the infinite cyclic covers. Deleting `g` cells to make it zero destroys the maps from finite complexes
     that carry the torsion, because their total passage over a deleted cell is zero only algebraically.
     Tubing the passages together creates loops, and the lifting argument fails for those.
   - *A warning for free products.* If each of `n` factors maps onto `Z`, then in the cover belonging to the map
     onto the free group of rank `n` the links between torsion subgroups are indexed by the edges of a tree, about
     one per translate, whatever `n` is. So counting in finite pieces of that cover does not exclude a
     surplus of one for all `n`. The amalgams over `<t>` do not have this defect: there the number of links per
     translate is `n`.
   - *What would revive it.* A version of the tower argument that bounds the rank of the map on twisted `H_2`
     from `n` independent finite-order elements, instead of only showing that it is not zero.
4. **Leary's groups `G_L(S)`.** For `L` acyclic and aspherical and `S` finite, the relation module of the presentation on
   the edges of `L` is stably free of rank `2F`, whatever `S` is, while the evident number of relators grows
   with `S`, and for `S = Z` no finite number is enough.
   - *Where it breaks.* The proof of geometric dimension 3 for `S = Z` (`raag-height-kernel-gd-three-criterion`)
     uses copies of `L` at arbitrarily large scale, seen from vertices whose height is in `S`. For finite `S` one
     can move the level away from `S` instead, but then the constant in the bound on fibres grows at the same rate
     as the scale. Three consecutive heights really have geometric dimension 2.
   - *What would revive it.* An argument at one fixed scale. The first case is `S = {0, 1, 2, 3}`.
5. **Embedding instead.** A finitely presented group of cohomological dimension 2 that contains a
   Bestvina--Brady kernel of geometric dimension 3 would itself have geometric dimension 3. It would be a finitely
   presented counterexample to Eilenberg--Ganea, and after adding trivial generators it would have a gap.
   - *Where it breaks.* Sapir's Higman embedding (arXiv:1103.3873, Theorem 1.1) needs an aspherical presentation of
     the subgroup, which such a kernel does not have.
   - *What would revive it.* A Higman embedding that preserves cohomological dimension 2.
