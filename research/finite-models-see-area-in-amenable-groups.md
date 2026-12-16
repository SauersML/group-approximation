---
rg: 2
id: finite-models-see-area-in-amenable-groups
kind: claim
title: In an amenable group with an aspherical finite presentation, permutation models exist with any density d of defects in which a word w fails with probability about 1 - (1-d)^A, for the number A of cells in the 2-chain that fills w
distinct_from:
  forcing-constant-is-area-in-dimension-two: that bounds the best factor between the failure of w and the failure of the relators, with finite covers, for groups with little second homology in finite covers; there the density of the defects is not controlled. This is for amenable groups and gives models at every density, which is what a bound for the rate of stability needs.
  hs-dehn-modulus-bounded-by-dehn-function: that is the upper bound of the failure of a word by its area, for unitary matrices; this is a lower bound, for permutations.
  centralized-cyclic-distortion-hs-dehn-tracks-area: that is one explicit family of unitary matrices for one group; this holds for all words in a class of groups, by labelling cells at random.
  slit-origami-z2-pair-has-rank-distance-half-l: that is one pair of permutations for Z^2 with a commutator of rank two; this is the statement about densities of defects, for all amenable groups with an aspherical presentation.
---

Let `G = <S | R>` be a finite presentation of an amenable group whose presentation complex is aspherical. (Examples: `Z^2`, and `BS(1,m) = <a, t | t a t^-1 = a^m>`.) Let `X` be the universal cover of the presentation complex; its 2-cells are the pairs `(g, r)` in `G x R`.
Let `w` be a word in `S` that is trivial in `G`, and `c_w` the 2-chain of `X` whose boundary is the loop of `w` at `1`. For a prime `p` let `|w|_p` be the number of cells whose coefficient in `c_w` is not divisible by `p`.

For `sigma : S -> Sym(n)` let `mov(w)` be the fraction of the points of `{1,...,n}` that `w(sigma)` moves.

**Theorem.** For every `d` in `(0,1]`, every `eta > 0` and every prime `p` there are `n` and `sigma : S -> Sym(n)` such that

    mov(r) <= d + eta    for all r in R,          mov(w) >= (1 - 1/p) (1 - (1 - d)^(|w|_p)) - eta.

**Consequences.**
1. The supremum of `mov(w) / max_r mov(r)` over all `n` and `sigma` is at least `|w|_p`, and it is at most the area of `w`. (This was proved earlier today in `forcing-constant-is-area-in-dimension-two`, where the supremum is called the forcing constant; it was found independently here.)
2. (*Speed limit for stability.*) Let `|w|_p >= 1` and `d = 1/|w|_p`: there are `sigma` in which every relator moves at most the fraction `1/|w|_p + eta`, and such that every `sigma'` that satisfies the relations exactly differs from `sigma`, for some generator, on at least the fraction `0.3/|w|` of the points. Here `|w|` is the length of `w`.

**Picture.** Put a few defects, far apart, into a large piece of the Cayley complex, and let going around a defect change a label. A loop notices every defect that it surrounds. So a short word that surrounds a large area fails at many places, although each relator fails at few. For `Z^2` these are square-tiled surfaces with few cone points.
