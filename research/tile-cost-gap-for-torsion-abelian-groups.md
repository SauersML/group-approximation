---
rg: 2
id: tile-cost-gap-for-torsion-abelian-groups
kind: claim
title: In an infinite torsion abelian group the cost of a tile is polynomial, exponential or infinite, and never less than quadratic
distinct_from:
  tile-sizes-in-abelian-groups: that gives the exact cost of two elements and an exponential upper bound; this decides the growth of the cost for all torsion abelian groups.
  tile-cost-between-linear-and-exponential: that gives a finitely generated group with polynomial cost; this shows that among torsion abelian groups there is a gap between polynomial and exponential.
---

For a group `G` let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile of `G` with at most `N` elements, and `∞` if there is no such `N`. If `m > |G|`, put `f_G(m) = |G|`.

## Statement

Let `G` be an infinite abelian group in which every element has finite order. Exactly one of the following holds.

1. **Polynomial.** The orders of the elements are bounded. Let `n` be the exponent of `G`, `k` the number of prime factors of `n` counted with multiplicity, and `P` the largest of them. Then

       κ m^2 ≤ f_G(m) ≤ (P m^2)^k

   with a constant `κ > 0`. If `G` is a vector space over the field with `p` elements, the cost is exactly quadratic up to constants: `κ m^2 ≤ f_G(m) ≤ 1 + (p−1)m(m−1)/2`.

2. **Exponential.** The orders are unbounded, but only finitely many primes divide them. Then there is a prime `p` such that `G` has elements of order `p^j` for all `j`, and for every such `p`, with `P` the largest prime that divides an order,

       p^{m−1} ≤ f_G(m) ≤ P^{m−1}   for all m ≥ 1.

3. **Infinite.** Infinitely many primes divide the orders. Then `f_G(2) = ∞`.

So there is a gap: no torsion abelian group has a cost between all polynomials and all exponential functions, and none between linear and quadratic. If `G` is a 2-group with unbounded orders, then `f_G(m) = 2^{m−1}` exactly.

**Idea.** For the exponential lower bound take the elements `0, g, pg, p^2 g, …`. Multiplying a tile by a number prime to its size gives a tile with the same centres. So no two centres can differ by any multiple of `g`. For the quadratic lower bound take the union of two complementary subspaces `U` and `V`. It has about `2|U|` elements, but its differences fill the whole space `U + V`, which has `|U|^2` elements.

**Literature.** We found no earlier statement about the growth of this cost (this graph and one web search, 2026-12-16).

**Questions.** In case 1, which exponents between 2 and `2k` occur? Is it always 2? Is there such a gap for all abelian groups? For groups with elements of infinite order a quadratic lower bound is known (`groups-with-hyperbolic-quotients-have-cheap-tiles`, statement 3), but no better one. In the integers it is known given the Coven–Meyerowitz conjecture (`integers-need-exponentially-large-tiles`).
