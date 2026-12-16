---
rg: 2
id: tile-sizes-in-abelian-groups
kind: claim
title: In an abelian group two elements that differ by an element of prime order q lie only in tiles whose size is divisible by q
distinct_from:
  tiles-of-bounded-size-in-rooted-tree-groups: that bounds tiles from above; this gives lower bounds, and decides for abelian groups when a bound exists.
---

A finite subset `T` of an abelian group `G` is a *tile* if every element of `G` is `t + d` for exactly one pair `t ∈ T`, `d ∈ D`, for some set `D`. For `m ≤ |G|` let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile with at most `N` elements, and `∞` if there is no such `N`.

## Statement

Let `G` be a nontrivial abelian group, finite or infinite.

1. If `T` is a tile of `G` and two different elements of `T` differ by an element of prime order `q`, then `q` divides `|T|`.
2. Let `P` be the supremum of the primes that are orders of elements of `G`, and `P = 2` if there are none. Then
   - if `P = ∞`, already `f_G(2) = ∞`: for every `N` there are two elements that lie in no tile with fewer than `N` elements;
   - if `P < ∞`, then `f_G(2) = P` and `f_G(m) ≤ P^{m−1}` for all `m ≤ |G|`.
3. Let `p` be prime and `m ≥ 2`. In the cyclic group `Z/p^{m−1}` the only tile that contains the `m` elements `0, 1, p, p^2, …, p^{m−2}` is the whole group. So `f(m) = p^{m−1}` there. In the Prüfer group `Z(p^∞)`, the union of the groups `Z/p^k`, we have `f(m) = p^{m−1}` for all `m ≥ 1` at once.

**Example for 3.** On a clock with 8 hours, the hours 0, 1, 2 and 4 lie in no tile except the whole clock.

**Example for 2.** In the direct sum of the groups `Z/q` over all primes `q`, every finite set lies in a finite tile, but not even for two elements is there a bound on its size. The group is countable and not finitely generated; every finitely generated abelian group has `P < ∞`.

**It needs commutativity.** In Thompson's group `V` any two elements lie in a tile with at most 3 elements, also if they differ by an element of large prime order.

**What is known.** The tool is the dilation lemma of Tijdeman (1995), with the proof by counting modulo a prime that Coven and Meyerowitz give for the integers ([arXiv math/9802122](https://arxiv.org/abs/math/9802122), Lemma 2.2 and Section 3). We found no earlier statement of 2 (this graph and one web search, 2026-12-16).
