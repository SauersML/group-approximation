---
rg: 2
id: non-mf-via-a-gap-the-regular-representation-misses
kind: route
title: "Dead for groups acting on trees and for Thompson's groups. Find a spectral gap that holds in all unitary representations, whose projection is 0 in the regular representation, in a group without property (T)"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-tree-group-has-a-regular-invisible-projection
---

**This road is closed for groups that act on finitely many trees with amenable common stabilizers, and for Thompson's groups `F`, `T` and `V`.** The obstacle is a theorem for each kind: `tree-groups-have-no-regular-invisible-projections` for the trees, and `commensurating-groups-have-no-invisible-projections` for Thompson's groups and all other groups that move a subset of a set only finitely much, with amenable stabilizers.

**The idea.** A proof by compression compares the exact ranks of projections that a spectral gap cuts out, and the projection that gives the contradiction has trace 0. Suppose that a group `G` without property (T) has a projection `r ≠ 0` over its full C*-algebra with `λ(r) = 0`. If `G` is a-T-menable, the class of `r` in K-theory is 0, because `λ` is an isomorphism there (Higson and Kasparov). In a near-representation the image of `r` is then a projection of rank 0. If one also shows that conjugation on matrices does not send `r` to 0, there is no near-representation.

**How far it got.** To the first step, the existence of `r`. Two sources were considered.
1. *A gap in the spectrum of a self-adjoint element* that the regular representation does not see.
2. *Holomorphic families.* Let a polynomial `f(z)` over the group algebra be invertible on the unit circle. In a near-representation the number of zeros of its determinant in the disc is a whole number, and if it is 0, the maximum principle bounds the inverse in the disc by its bound on the circle, whatever the size. This is not a second source: a family that is singular in the disc, although the regular representation sees no zero there, gives a projection `r` as above (step 6 of `tree-groups-have-no-regular-invisible-projections-proof`).

**Where it dies.** For the groups named above there is no such `r`. A continuous path of unitary representations joins the regular representation to one that contains the trivial representation, and a projection cannot appear on the way.

**What is not closed.**
- *a-T-menable groups to which neither theorem is known to apply*, for example `SL_2(Z[1/p])`. First step: decide whether a similar path of unitary representations, continuous in the operator norm, exists for them. If it does, the road is closed there too.
- *A gap that holds only in near-representations by finite matrices.* The two theorems say nothing about it.
