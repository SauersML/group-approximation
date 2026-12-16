---
rg: 2
id: vanishing-homology-in-all-covers-positive-l2-betti
kind: claim
title: For every prime p and n >= 3 some finite n-dimensional complex has H_n = 0 with coefficients F_p and Q in every covering, and yet its n-th L^2-Betti number is positive
distinct_from:
  integral-matrices-can-have-eigenvalue-one-over-p: that is the statement about matrices over integral group rings; this is its meaning for spaces and their coverings.
  complex-with-irrational-and-torsion-free-lattices: that is about irrational values of L^2-Betti numbers; here the point is that ordinary Betti numbers of all coverings vanish.
---

**Statement.** Let `p` be a prime and `n >= 3`. There is a finite connected CW complex `Y` of dimension `n` such that

- `H_n(Y'; F_p) = 0` and `H_n(Y'; Q) = 0` for every connected covering `Y'` of `Y`, finite or infinite, the universal covering included;
- the `L^2`-Betti number `b_n^(2)` of the universal covering of `Y`, with respect to `pi_1(Y)`, is positive.

**Why it is surprising.** `L^2`-Betti numbers were introduced as the average size of homology on an infinite covering. If `pi_1(Y)` is residually finite, Lück's theorem says that `b_n^(2)` is the limit of `b_n(Y_i; Q)/[pi_1(Y) : pi_1(Y_i)]` along the finite regular coverings `Y_i` that belong to a nested sequence of normal subgroups with trivial intersection, and it is at most the lower limit of the same numbers with coefficients `F_p`. So no finite complex with residually finite fundamental group has the two properties. For the complexes built here even a sofic fundamental group is impossible: their boundary map in degree `n` is a square matrix that is the identity modulo `p`, and by Thom (https://arxiv.org/abs/math/0701294, Theorem 1.1) such a matrix has no kernel over a sofic group. In these complexes the `L^2`-Betti number counts something that no covering shows, neither rationally nor modulo `p`.

**What does not follow.** It is not shown that every finite complex with the two properties has a fundamental group that is not sofic. Nothing is said about aspherical complexes, about closed manifolds, or about torsion-free fundamental groups.
