---
rg: 2
id: copies-of-a-hyperbolic-group-are-logarithmically-apart
kind: claim
title: For a torsion-free hyperbolic group D without sofic quotients, m copies of D imitate k >= m copies with share exactly m/k
distinct_from:
  kazhdan-hyperbolic-group-with-no-sofic-quotient: that gives such a group D; this computes how well powers of D imitate each other.
  lamp-degrees-are-ordered-by-divisibility: that compares lamp groups, whose sofic radicals are abelian; here the groups have no sofic quotient at all.
---

Notation as in `imitation-order-carries-the-sofic-radical`. Let `D` be a nontrivial torsion-free word-hyperbolic group such that every homomorphism from `D` to a sofic group is trivial. Such groups exist by Sandhu and Thom, arXiv:2610.24836, Corollary B; one with property (T) is in `kazhdan-hyperbolic-group-with-no-sofic-quotient`.

**Theorem.**
1. `c(D^k | D^m) = min(1, m/k)` for all `k, m >= 1`. So on the powers of `D` the distance `-log c` is `log(k/m)` for `k >= m`, and `0` for `k <= m`.
2. So `D, D^2, D^3, ...` all have the same degree for `<=`, but `D <_1 D^2 <_1 D^3 <_1 ...` is strictly increasing for `<=_1`: one copy of `D` can imitate two copies half of the time, and no better.
3. `D` is not below any group whose sofic radical is soluble, in particular not below the lamp groups `W_A` of `lamp-degrees-are-ordered-by-divisibility`. The lamp group `W_(Z/n)`, `n >= 2`, is not below `D`. So `D` and `W_(Z/2)` are incomparable, both for `<=` and for `<=_1`.
4. `c(D * D | D) = 1`. So for `<=_1` the free product `D * D` has the same degree as `D`, while the direct product `D x D` is strictly higher. The equality `c(D * D | D) = 1` holds for every torsion-free hyperbolic group that is not cyclic. It is a known theorem in new words: Baumslag, Myasnikov and Remeslennikov (*Algebraic geometry over groups I*, J. Algebra 219 (1999), in the proof of Proposition 13) show that `D * F` is discriminated by `D` for free groups `F`, and `D * D` is a subgroup of `D * Z`.

**Meaning.** For permutation models the best share is always `0` or `1`, because models can be amplified. With labels in a nonsofic group this zero-one law can fail, and here the number between `0` and `1` counts copies. (It does not fail for every nonsofic group: if `H` contains every finite multiplication table, then `c(G|H) = 1` for all `G`.)
