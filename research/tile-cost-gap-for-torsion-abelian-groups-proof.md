---
rg: 2
id: tile-cost-gap-for-torsion-abelian-groups-proof
kind: route
title: Centres never differ by a multiple of g, or by an element of the sum of two subspaces
target: tile-cost-gap-for-torsion-abelian-groups
requires:
  - tile-sizes-in-abelian-groups
  - tile-cost-between-linear-and-exponential
  - lamplighter-tiles-are-much-larger-than-balls
  - groups-with-hyperbolic-quotients-have-cheap-tiles
---

`G` is an infinite torsion abelian group, written additively. If `T` is a tile of `G`, say `T ⊕ D = G`, and `H` is a finite subgroup that contains `T`, then `T ⊕ (D ∩ H) = H`, since `t + d ∈ H` gives `d ∈ H`. Every finite subset of `G` lies in a finite subgroup.

*The three cases.* If the orders are unbounded and only finitely many primes divide them, then for one of these primes `p` the powers of `p` that divide an order are unbounded, and `G` has elements of order `p^j` for all `j`. So exactly one case holds. Case 3 is statement 2 of `tile-sizes-in-abelian-groups`.

## Case 2

The upper bound is statement 2 of `tile-sizes-in-abelian-groups`. For the lower bound let `m ≥ 2`, let `g` have order `p^{m−1}`, and let `T` be a tile that contains the `m` elements

    0, g, pg, …, p^{m−2} g.

Let `H` be a finite subgroup that contains `T`, and `D' = D ∩ H`, so `T ⊕ D' = H`.

*Claim.* Two different elements of `D'` never differ by an element of `⟨g⟩`.

*Proof.* Suppose `d − d' = jg ≠ 0`. Write `j = u p^i` with `u` prime to `p` and `0 ≤ i ≤ m − 2`. By the Chinese remainder theorem there is a positive integer `u'` with `u' ≡ u` modulo `p^{m−1}` and `u' ≡ 1` modulo every prime `q ≠ p` that divides `|T|`. It is prime to `|T|`, and `u' p^i g = jg`. By the remark after the dilation lemma in the proof of `tile-sizes-in-abelian-groups`, `u'T ⊕ D' = H`. The set `u'T` contains the different elements `0` and `u' p^i g`, and

    0 + d = u' p^i g + d'.

These are two representations of one element, a contradiction. ∎

So each coset of `⟨g⟩` in `H` contains at most one element of `D'`. Hence `|D'| ≤ |H|/p^{m−1}`, and `|T| = |H|/|D'| ≥ p^{m−1}`. For `m = 1` the bound is trivial.

For a 2-group with unbounded orders `p = P = 2`.

## Case 1, upper bound

Let `n = p_1 p_2 ⋯ p_k` with primes `p_i`, and `G_i = p_1 ⋯ p_i G`. So `G = G_0 ⊇ G_1 ⊇ … ⊇ G_k = 0`, and `p_i` kills `G_{i−1}/G_i`, which is a vector space over the field with `p_i` elements. By the by-product in `lamplighter-tiles-are-much-larger-than-balls` its cost is at most `1 + (p_i − 1)m(m−1)/2 ≤ p_i m^2`. By statement 1 of `tile-cost-between-linear-and-exponential`, used `k − 1` times, `f_G(m) ≤ ∏ p_i m^2 ≤ (P m^2)^k`.

## Case 1, lower bound

There is a prime `p` such that `G[p] = {x : px = 0}` is infinite. Otherwise all maps `x ↦ p_i x` on `G` would have finite kernels, and `G`, which is killed by their composition, would be finite. So `G` contains an infinite vector space over the field with `p` elements.

Statement 3 of `groups-with-hyperbolic-quotients-have-cheap-tiles`, with `A = G`, gives `f_G(m) ≥ κm^2`. In the present case the argument is short. Let `r` be the largest number with `2p^r ≤ m`; we may assume `r ≥ 1`. Let `U, V ⊆ G[p]` be subspaces of dimension `r` with `U ∩ V = 0`, and let `T` be a tile that contains `F = U ∪ V`. Let `H` be a finite subgroup that contains `T`, and `T ⊕ D' = H`. The sets `F + d`, `d ∈ D'`, are disjoint, so no two elements of `D'` differ by an element of `F − F = U + V`. So each coset of `U + V` in `H` contains at most one element of `D'`, and `|T| = |H|/|D'| ≥ |U + V| = p^{2r} ≥ m^2/(4p^2)`. As `|F| ≤ m` and `f_G` is nondecreasing, `f_G(m) ≥ m^2/(4p^2)`.

For a vector space the upper bound is the by-product cited above. ∎
