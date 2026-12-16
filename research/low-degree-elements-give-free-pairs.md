---
rg: 2
id: low-degree-elements-give-free-pairs
kind: claim
title: A division ring with a noncentral element of degree at most 4 over its centre contains a nonabelian free multiplicative group
artifacts: [research/artifacts/op-rings/cubic_quartic_identities.py]
---
**Statement.** Let `D` be a division ring with centre `k`, and suppose that some `a in D`, not in `k`, is algebraic over `k` of degree at most `4`. Then `D*` contains a nonabelian free group.

There is no condition on `k` or on the dimension of `D`.

**Consequences.** Let `D` be a noncommutative division ring without nonabelian free subgroups in `D*`, a counterexample to [[lichtman-conjecture-free-pairs-in-division-rings]]. Then:

1. Every subfield of finite degree `> 1` over the centre `k` has degree at least `5`, is separable, and has no nontrivial automorphism over `k`; the same holds for all fields between it and `k`.
2. The order of every torsion element of the group `D*/k*` is prime to `6`. (If the order `n` of `ak*` is divisible by `p = 2` or `3`, then `a^{n/p}` is not central and has degree at most `p` over `k`.)

Conjecture 3 of Gonçalves and Mandel says that a subnormal subgroup of `D*` contains a free pair if it has a torsion element modulo the centre. Consequence 2 settles this for the group `D*` itself when the order is divisible by `3`; for even order they proved it.

**What is new.** Degree `2`, and all cases in which `k(a)` has a nontrivial automorphism over `k` or is not separable, follow from known results; see [[normalized-subfields-give-free-pairs]]. This leaves cubic elements with Galois group `S_3` and quartic elements with group `A_4` or `S_4`. For a countable centre and infinite dimension we found no earlier result on these (searches on 2026-12-16). For uncountable centres the conjecture is a theorem of Chiba.

**The reason.** Split the minimal polynomial `f` of `a` over `D`, with a central variable: `f = (x-a_3)(x-a_2)(x-a_1)` in degree `3`, `f = gh` with two quadratic factors in degree `4`. Since `f` is central, the coefficients satisfy so many relations that they generate a ring which is finite over its centre. In terms of representations these factorizations are described by the star-shaped quivers of type `Ẽ_6` and `D̃_4`, which are tame. From degree `5` on the corresponding quivers are wild, and this method ends.
