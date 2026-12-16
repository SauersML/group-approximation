---
rg: 2
id: approximation-by-extension-closed-finite-classes
kind: claim
title: For an extension-closed class V of finite groups, the V-approximable groups are exactly the extensions with abelian kernel of the subgroups of P/M, P pro-V and M closure-closed; this decides which free and graph products are V-approximable
distinct_from:
  every-weakly-sofic-group-is-in-class-s: that is the case of all finite groups, where no abelian kernel is needed; this treats every extension-closed class, where a missing prime changes the answer, and it adds closure under abelian kernels.
  closure-weakly-sofic-class-permanence: that gives closure properties of the class S for profinite groups; this carries them over to pro-V groups and compares the result with V-approximability.
  finite-groups-approximable-by-p-or-nilpotent-groups: that decides finite groups for p-groups and nilpotent groups; this is a structural description of all approximable groups, for classes closed under extensions, so not for nilpotent groups.
  finite-hirsch-solvable-p-group-approximation: that gives a criterion by quotients of subgroups for virtually solvable groups of finite Hirsch length; this has no restriction on the group, but its condition is not a condition on quotients.
---

**Setting.** Let `V` be a class of finite groups that is closed under isomorphism, subgroups, quotients and extensions, and contains a nontrivial group. Let `pi` be the set of primes `p` with `Z/p in V`; equivalently, the primes that divide the order of a group in `V`. Examples: all finite groups, finite solvable groups,
finite `p`-groups. Every finite solvable group whose order has only prime divisors in `pi` is in `V`.

- `H` is *V-approximable* if there are `delta(g) > 0` for `1 != g in H` such that for every finite `B` in `H` and `eps > 0` there are `Q in V`, a conjugation-invariant length function `l` on `Q` and a map `phi : B -> Q` with `l(phi(g) phi(h) phi(gh)^-1) < eps` for `g, h, gh in B` and `l(phi(g)) >= delta(g)` for `1 != g in B`. Here `l >= 0`,
  `l(x) = 0` if and only if `x = 1`, `l(x^-1) = l(x)`, `l(xy) <= l(x) + l(y)`. For all finite groups this is weak soficity. This is Definition 1 of Nikolov--Schneider--Thom, arXiv:1703.06092, and Definition 1.1 of Holt--Rees, arXiv:1601.01836, for the class of all pairs `(Q, l)`, `Q in V`, up to normalizations: both ask `phi(1) = 1`, the first allows the value infinity, the second asks `l <= 1`. By Lemma 1 of the proof this gives the same groups.
  Glebsky, arXiv:1506.06940, Definition 3, allows pseudo-length functions; this gives the same groups, because `V` is closed under quotients.
- `S_V` is the class of groups that embed in `P/M`, with `P` a pro-V group and `M` an abstract normal subgroup of `P` that contains the closure of each of its finitely generated subgroups.
- A *pi'-element* is an element of finite order prime to all `p in pi`. If `pi` is the set of all primes, only `1` is one.

**Theorem.**

1. Every group in `S_V` is V-approximable. `S_V` is closed under subgroups, direct products and graph products, in particular free products. A group is in `S_V` if all its finitely generated subgroups are, or if it is residually in `S_V`. If `N` is normal in `E`, `N in S_V` and `E/N` is residually in `V`, then `E in S_V`.
2. *Abelian kernels.* If `T` is an abelian normal subgroup of `E` and `E/T in S_V`, then `E` is V-approximable. If moreover `T` has no nontrivial pi'-element, for example if `pi` is the set of all primes, then `E in S_V`.
3. *Description.* Let `H` be V-approximable. Its pi'-elements form an abelian normal subgroup `T(H)`, and `H/T(H) in S_V`. So a group is V-approximable if and only if it has an abelian normal subgroup with quotient in `S_V`; and `S_V` consists of the V-approximable groups without nontrivial pi'-elements.
4. *Graph products.* A graph product of nontrivial groups `G_v` is V-approximable if and only if all `G_v` are, and every vertex `v` for which `G_v` has a nontrivial pi'-element is adjacent to all other vertices. In particular, a free product of two nontrivial groups is V-approximable if and only if both are and neither has a nontrivial pi'-element.

**Consequences.**

- *A dichotomy.* The class of V-approximable groups is closed under free products if and only if `V` contains all finite solvable groups. If `Z/p in V` for all primes `p`, then `V`-approximable means "in `S_V`", and all closure properties in 1 and 2 hold for it. If `Z/q` is not in `V`, then `Z/q` is V-approximable by 2, and `Z/q * Z/q` is not by 4.
- *Solvable groups.* If `V` contains all finite solvable groups, then every solvable group, and every residually solvable group, is V-approximable. More generally, if `K` is normal in `E`, `K` is residually solvable and `E/K` is V-approximable, then so is `E`.
- For all finite groups: `residually-solvable-by-weakly-sofic-is-weakly-sofic`.

- *Finite groups.* A finite group is in `S_V` if and only if it is in `V`. So a finite group is V-approximable if and only if it has an abelian normal subgroup with quotient in `V`.

**Checks on known cases.** For finite `p`-groups the last statement is part of `finite-groups-approximable-by-p-or-nilpotent-groups`, where it is proved in another way.
Nontrivial finitely generated perfect groups are not approximable by finite solvable groups (Nikolov--Schneider--Thom, arXiv:1703.06092, Theorem 1). This agrees with 2: if `V` is the class of finite solvable groups, `E` is finitely generated and perfect and `E/T in S_V`, then `E/T` is perfect and V-approximable, so `E/T = 1` by that theorem, and `E` is abelian and perfect, so trivial.

**What it rests on.** 1 and 2 use no deep theorem. 3 and 4 use Theorem 1.2 of Nikolov--Segal (`nikolov-segal-generation-by-conjugates`) for groups in `V`. In general that theorem depends on the classification of finite simple groups. For finite `p`-groups what is needed is elementary.

**Literature.** For all finite groups, the case of a residually finite quotient in 1 is Glebsky, Rev. Mat. Iberoam. 39 (2023), 1097--1104, Theorem 1.1, and closure under free and graph products is Conjecture 6.16 of Alekseev--Bradford, arXiv:2601.18742 (see `every-weakly-sofic-group-is-in-class-s`). Subgroups, products and residually `V` groups are in Holt--Rees and Nikolov--Schneider--Thom.
Glebsky's Lemma 1.2 describes weakly sofic groups as subgroups of quotients of products of finite groups by arbitrary normal subgroups. We found the abelian kernels, the description in 3, the criterion in 4 and the dichotomy in no source: web searches and arXiv listings on 2026-12-15 and 16. MathSciNet was not searched.

Thom, arXiv:1712.01052, Question 2.5, asks whether finitely presented groups approximable by finite solvable groups are residually finite-solvable. `fp-nil-approximated-group-is-not-residually-finite` answers this in the negative by a quotient of Abels' group. The Baumslag--Solitar group `BS(2,3)` is another answer. It is finitely presented and not residually finite. It is residually solvable, because the kernel of its map to the metabelian group `Z[1/6] x| Z` acts freely on the Bass--Serre tree and so is free. So it is approximable by finite solvable groups by the consequence on solvable groups above. Thom mentions `BS(2,3)` directly after the question, as residually solvable and approximable by finite groups.

**Status of the checking.** Three independent agents read statement and proof, and one of them also read the corrected text; no human mathematician has. See `research-reviews/approximation-by-extension-closed-finite-classes-proof.md`.
