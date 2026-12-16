---
rg: 2
id: nonstandard-word-character-sums-bounded-below
kind: claim
title: For a word w of finite primitivity rank r >= 3 that is primitive modulo commutators, the sum of χ(1) E_w[χ] over the irreducible characters of S_N other than the trivial and the standard one is at least -o(N^(2-r)) along some sequence of N
---

**Notation.** `F` is a free group of rank `m`, `w` an element of `F`, and `E_w[χ]` is the expectation of `χ(w(σ_1,...,σ_m))` for independent uniform `σ_i` in the symmetric group `S_N`. The primitivity rank `π(w)` is the smallest rank of a subgroup of `F` that contains `w` as a non-primitive element, and infinity if `w` is primitive.

**Statement.** Let `r = π(w)` be finite and at least three, and suppose that the image of `w` in the abelianization `Z^m` is part of a basis. Then there are infinitely many `N` with

`Σ χ(1) E_w[χ] >= -ε_N N^{2-r}`, `ε_N -> 0`,

where the sum is over all irreducible characters `χ` of `S_N` except the trivial one and the standard one of degree `N-1`.

**In words.** Let `G = F/<<w>>`. The number of homomorphisms from `G` to `S_N` is `(N!)^{m-1} Σ_χ χ(1) E_w[χ]`, over all `χ`. For a primitive word it is `(N!)^{m-1}`. The statement implies that for the words in question it is larger for infinitely many `N`.

**Status: open**, and it is not clear what to expect in general. It holds for `w = a^3 b^5 c^7`, by the count below. For each fixed stable character `χ`, Hanany and Puder, *Word measures on symmetric groups*, https://arxiv.org/abs/2009.00897, conjecture `E_w[χ] = O(χ(1)^{1-π(w)})`, which would make its term `o(N^{2-r})`. This says nothing about the sum over all characters.

For `r = 2` the analogous statement is false, by Baumslag's group; see the remark in the route below. So a proof has to use `r >= 3`.

**What it is for.** `one-relator-free-completion-from-character-decay`.

## Attempts

**A two-sided bound is false.** The first version of this page asked for `|Σ χ(1) E_w[χ]| = o(N^{2-r})`. A referee refuted it with `w = a^3 b^5 c^7`. The image of `w` in `Z^3` is `(3,5,7)`, part of a basis. The group `G` is parafree, so its two-generator subgroups are free and `r >= 3`; it maps onto `Z/3 * Z/5 * Z/7`, which needs three generators, so `w` is not primitive and `r = 3`. All triples of permutations with `a^3 = b^5 = c^7 = 1` solve `w = 1`. The number of solutions of `x^k = 1` in `S_N` is `(N!)^{1-1/k+o(1)}`, so the sum over all characters is at least `(N!)^{1-1/3-1/5-1/7+o(1)}`, which tends to infinity. The exact number of these triples divided by `(N!)^2` is `16.0...` for `N = 10` and `8.5... x 10^9` for `N = 30`. So characters of large degree can dominate, and only a bound from below can be hoped for.
