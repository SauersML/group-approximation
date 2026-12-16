---
rg: 2
id: normalized-subfields-give-free-pairs
kind: claim
title: In a division ring without free pairs, whatever normalizes a commutative subfield centralizes it
---
**Statement.** Let `D` be a division ring with centre `k`, `K` a commutative subfield of `D` and `b in D*`. Suppose that `b` does not commute with all elements of `K`, and that

* `bKb^{-1} ⊆ K`, or
* `bα - αb in K` for all `α in K`.

Then `D*` contains a nonabelian free group.

**Consequences, for a division ring `D` with no nonabelian free subgroup in `D*`.**

1. If `bab^{-1}` or `ba - ab` is a rational function of `a` with coefficients in `k`, then `ab = ba`. (Take `K = k(a)`.) For instance `bab^{-1} = a^2` is impossible unless `a` is `0` or `1`, and `bab^{-1} = a + 1` and `ba - ab = 1` are impossible.
2. Let `L` be a subfield of `D` that contains `k` and has finite degree over `k`. Then `L/k` is separable and has no automorphism except the identity.
3. Every element of finite order in `D*` is central.

**Credit.** Consequences 2 and 3 are essentially known, in the stronger form for subnormal subgroups: Gonçalves and Mandel, *Are there free groups in division rings?*, Israel J. Math. 53 (1986), 69–80, treat `L = k(a)` with a nontrivial automorphism, noncentral `a` with `a^p in k` in characteristic `p`, and all noncentral `a` of degree 2 (Theorem 3.3 and Propositions 3.6 and 3.7 of the preprint, https://repositorio.usp.br/item/000316696); consequence 3 is credited there to Gonçalves 1984. The statement is a direct application of the theorem of Bell and Gonçalves in [[free-pairs-in-division-rings-known-cases]].
