---
rg: 2
id: when-a-normal-subgroup-can-be-hidden-proof
kind: route
title: Let the group act on N by conjugation, and hide a central element by gluing it to a hidden central element
target: when-a-normal-subgroup-can-be-hidden
requires:
  - sofic-radical-soficization
  - free-lamp-radical-is-free
  - hill-extensions-over-sl6z-are-nonsofic
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
---

**Two facts.** (a) If `f: G -> H` is a homomorphism, then `f(Rad_P(G)) <= Rad_P(H)`: compose with homomorphisms from `H` to groups in `P`. In particular `Rad_P(A) <= Rad_P(G)` for `A <= G`. (b) `Rad_P(G)` is normal in `G`, as an intersection of kernels.

**Part 2.** Let `N` be normal in `G`, let `c: G -> Aut(N)` be conjugation and `A = c(G)`, a countable group with `Rad_P(A) = 1`. By (a), `c` kills `Rad_P(G)`. So an element of `N ∩ Rad_P(G)` commutes with all of `N`.

**Part 1.** "If" is Part 2, because the center of `N` is trivial. "Only if": let `A <= Aut(N)` be countable with `Rad_P(A) != 1`. The center of `N` is trivial, so `N` is isomorphic to the group `I` of inner automorphisms. Put `G = I A <= Aut(N)`, a countable group in which `I` is normal, and `M = Rad_P(G)`. By (a), `M` contains `Rad_P(A)`, so `M != 1`. Suppose `M ∩ I = 1`. Both groups are normal in `G`, so they commute. But an automorphism `f` that commutes with every inner automorphism satisfies `f(n) n^-1 in Z(N) = 1` for all `n`, so `f = 1`, a contradiction. So `I` is a normal subgroup of `G` that meets `Rad_P(G)`, and `N` is not safe.

**Part 3.** Let `z != 1` be central in `N`. If `z` has finite order, replace it by a power of prime order `p`.

*Order `p`.* By `hill-extensions-over-sl6z-are-nonsofic` with `n = p` there is a countable group `E` with a central subgroup `<e>` of order `p` that every homomorphism from `E` to a sofic group kills.

*Infinite order.* By `thom-deligne-extensions-nonsofic-in-genus-at-least-5` there is a countable group `E` (the group `E_5`) with a central element `e` of infinite order that every homomorphism from `E` to a sofic group kills: `e` is twice a generator of the kernel of `E_5 -> Sp(10,Z)`.

In both cases let `G = (N x E) / <(z, e^-1)>`. The subgroup that is divided out is central, and it meets `N x 1` and `1 x E` trivially, because `z` and `e` have the same order. So `N` and `E` embed in `G`, `N` is normal, and `z = e` in `G`. By (a) `z` lies in `Rad_sof(G)`. So `N` is not safe.

**The last sentence of the theorem.** A group is sofic if and only if its finitely generated subgroups are, and `Rad_sof(A) = 1` if and only if `A` is sofic (`sofic-radical-soficization`). If all finitely generated subgroups of `Aut(N)` are sofic, then `c(G)` is sofic for every group `G` in which `N` is normal, countable or not, and Part 2 applies to it.

**Corollaries.** Let `N` be finitely generated and residually finite. By Baumslag's theorem `Aut(N)` is residually finite, so `Rad_P(A) = 1` for all `A <= Aut(N)` if `P` contains the finite groups, and Parts 1 and 2 apply. Free groups of finite rank and the groups of closed surfaces are residually finite, and their centers are trivial in the cases named. If `N = Rad_P(G)`, then `N = N ∩ Rad_P(G)` is contained in its own center.

*Extensions.* If `G/N` is sofic, then `Rad_sof(G) <= N`. If `N` is safe, then `Rad_sof(G) = N ∩ Rad_sof(G) = 1`.

*Contrast.* For Hill's extension `E` of `Upsilon` by `Z/n` the hidden part is exactly `Z/n`, by item 2 of that page. For Deligne's group `E_g`, `g >= 5`, it is `2Z`, by item 3 of that page. For the group `H_K` of `free-lamp-radical-is-free` it is a nontrivial free group `F`, normal in a free product of `|G/Gamma|` nontrivial groups. There are at least three factors, because a subgroup of index 2 is normal, and such a free product has no infinite cyclic normal subgroup. If the rank of `F` were finite, it would be at least 2, `F` would be safe, and `F = F ∩ Rad_sof(H_K) = 1`. So the rank is infinite.
