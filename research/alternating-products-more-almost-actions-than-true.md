---
rg: 2
id: alternating-products-more-almost-actions-than-true
kind: claim
title: Some residually finite diagonal products of alternating groups have at least (d!)^c almost actions on d points for every c < 2 and infinitely many d, but at most e^{O(d)} d! true ones, so they are not flexibly permutation stable
root: true
distinct_from:
  hyperbolic-rf-not-flexibly-p-stable: that passes flexible stability to a quotient by a finitely generated kernel; here the kernel is an infinite sum of finite groups, and the proof counts actions.
  almost-action-density-bounds-permutation-stability: that defines the densities and compares them for stable groups; this constructs groups for which they differ.
  torsion-groups-with-many-almost-representations: that is for complex matrices with errors measured by rank.
---
Notation (the densities b(G) of almost actions and s(G) of types of true actions, and k-flexible stability in permutations) as in `almost-action-density-bounds-permutation-stability`.

**Theorem.** Let A and B be infinite finitely generated simple groups that are limits of finite groups in the space of marked groups (LEF groups), for example derived subgroups of topological full groups of infinite minimal subshifts. There are numbers k_1 < k_2 < ... and a finitely generated subgroup G of the product of the alternating groups Alt(k_1), Alt(k_2), ... such that

1. G contains the direct sum T of all Alt(k_m), and G/T is isomorphic to the free product A * B;
2. the finite quotients of G are exactly the finite partial products of the Alt(k_m);
3. G has e^{O(d)} types of actions on d points, so s(G) = 0;
4. b(G) >= 1: for each finite list of relations of G and each c < 2 there are infinitely many d such that at least (d!)^c n-tuples of permutations of d points satisfy the list exactly.

So G is residually finite, and it is not k-flexibly stable in permutations for any k >= 1.

**In plain words.** A finite list of relations of G cannot tell G from A * B. Finite groups that approximate A and B act on d points, and the two actions can be put together in about d! ways, because nothing links them. A true finite action of G has to come from finitely many alternating groups, and these are so rigid that there are only e^{O(d)} types; beyond this only the names of the points are free.

**What decides here.** B. H. Neumann's groups are of the same kind, but there the quotient G/T is amenable. Levit and Lubotzky proved that those are stable in permutations. The first step that fails for them is the lower bound for almost actions: the limit has no two parts that can be moved independently, and we expect b = 0 there, because sofic approximations of an amenable group are unique up to small errors. So for diagonal products of alternating groups the limit G/T can decide.

**What does not see it.** T is the limit of the kernels of the finite quotients G -> Alt(k_m). So near free almost actions of G/T and the regular actions of the finite quotients Alt(k_m) of G look alike in every bounded neighbourhood of almost every point, and there are enough finite quotients. The count still tells them apart. The known argument that passes flexible stability to quotients does not apply either, because T is not finitely generated.

**Trust.** The proof uses published theorems: simplicity and finite generation (Matui) and the LEF property (Grigorchuk and Medynets) for the example of A and B; Burnside's theorem on transitive groups of prime degree; Bochert's bound for the minimal degree of 2-transitive groups; subgroups of small index in alternating groups (Dixon and Mortimer, *Permutation Groups*, Theorem 5.2A); primes in arithmetic progressions. It was read by independent AI agents only.

**Literature (searched 2026-12-16, WebSearch).** Residually finite groups that are not flexibly stable in permutations are known: products such as F_2 x F_2 by Ioana, https://arxiv.org/abs/1909.00282, and a hyperbolic group, https://arxiv.org/abs/2512.15494. Levit and Lubotzky, https://arxiv.org/abs/1910.11722, treat Neumann's groups, and Bradford, https://arxiv.org/abs/2211.15249, local versions. LEF: https://arxiv.org/abs/1105.0719. We found no earlier instability result for diagonal products and no earlier proof of instability by counting.

**What it says about soficity.** Nothing new: G is residually finite.
