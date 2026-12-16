---
rg: 2
id: product-sets-grow-by-1-2-or-infinity
kind: claim
title: "In an infinite group the smallest possible growth |AB|/k of the product of two large sets with k elements has lower limit 1, 2 or infinity and nothing else; the upper limit can be every real number from 1 to 2, or infinity"
distinct_from:
  near-actions-of-nilpotent-groups: "That is about actions with finitely many mistakes. This is about the sizes of products of finite sets in a group."
---

**Setting.** Let `G` be an infinite group. For finite subsets `A, B` let `AB` be the set of all products `ab`. Let `m_G(k)` be the smallest size of `AB` for `A, B` in `G` with `|A| = |B| = k`. (This is `mu_G(k,k)` in the notation of Eliahou and Kervaire.) Let

    L(G) = liminf m_G(k)/k,     U(G) = limsup m_G(k)/k      (k to infinity).

These two numbers do not depend on any choice, not even on generators. In words: how much must two large sets grow when they are multiplied, if they are chosen as well as possible?

**Theorem 1** (one, two, infinity). `L(G)` is 1, 2 or infinite.

| `L(G)` | exactly if | example |
|---|---|---|
| 1 | `G` has finite subgroups of arbitrarily large order | the lamplighter group |
| 2 | the finite subgroups have bounded orders, and `G` has an element of infinite order | `Z^d` with `d >= 1`, free groups of rank at least 1, `SL_n(Z)` with `n >= 2` |
| infinite | the finite subgroups have bounded orders, and all elements have finite order | free Burnside groups of rank at least 2 and odd exponent at least 665 |

For products `A_1 A_2 ... A_n` of `n` sets with `k` elements, `n >= 2`, the lower limit is 1, `n` or infinite, in the same three cases. In the second case, if the finite subgroups have order at most `M`, the smallest size lies between `nk - (n-1)M` and `nk - (n-1)`. The lower limits are the same if one allows only `A_1 = A_2 = ... = A_n`.

**Theorem 2** (the upper number). If `L(G)` is 2 or infinite, then `U(G) = L(G)`. If `L(G) = 1`, then `1 <= U(G) <= 2`. Each real number `u` with `1 <= u <= 2` is `U(G)` for a group `G` with two generators, and also for an abelian group in which all elements have finite order. So the pairs `(L(G), U(G))` are exactly `(1, u)` with `1 <= u <= 2`, `(2, 2)` and `(infinite, infinite)`.

**An exact formula.** Suppose that with each number `h` that is the order of a finite subgroup of `G`, also `2h` is one. Then `m_G(k)` is the smallest order of a finite subgroup that is at least `k`.

**Theorem 3** (a program cannot tell). There is no algorithm that finds out, for a finite presentation of an infinite group `G`, whether `L(G)` is 1 or 2.

**In words.** In an infinite group two large sets can do one of three things. They can hide in a closed room, a finite subgroup, and not grow at all. If there are no large closed rooms, but a street that never comes back, two pieces of the street give a piece that is twice as long, and nothing better exists. If there is neither, each choice of large sets explodes: the product is a thousand times larger, a million times larger, as soon as the sets are large enough.

**How it is proved.** The number 2 is Olson's theorem of 1984 on `|AB|`. That large sets explode if there are no large rooms and no streets follows from the theorem of Breuillard, Green and Tao on approximate groups. The upper number depends only on the list of orders of finite subgroups, if this list can be doubled: it is the largest gap (as a ratio) that comes back again and again in the list. Then one chooses primes such that the largest gaps far out in the list come down to `u`.

**What is known.**

- For finite abelian groups `m_G(k)` is known exactly: the minimum of `(2 ceil(k/h) - 1) h` over all orders `h` of subgroups (Eliahou, Kervaire and Plagne 2003); for solvable groups there are bounds by Eliahou and Kervaire. By Kneser's theorem the same formula, with the orders `h` of finite subgroups, holds for infinite abelian groups; these are the subject of Eliahou and Kervaire, Minimal sumsets in infinite abelian groups, J. Algebra 287 (2005), 449-457 (we have not seen the text). So for abelian groups Theorem 1 (for two sets) and Theorem 2 are statements about this formula. For a torsion-free group other than the trivial one `|AB| >= |A| + |B| - 1` (Kemperman 1956), so `m_G(k) = 2k - 1`.
- In a group without large finite subgroups and without elements of infinite order, sets with `|AA| <= K|A|` have bounded size, for each `K`. This is a direct consequence of the theorem on approximate groups; we do not claim it as new. For three factors in Burnside groups of large odd exponent, Coulon and Steenbock (arXiv 2102.10885, Theorem 1.2) have the bound `|V^3| >= (c|V|)^2` if `V` is not contained in a finite cyclic subgroup.
- We found neither the two numbers for all infinite groups nor their lists of values (eight web searches on 2026-12-16, two of them by the referee, topic words: small doubling, minimal sumsets, infinite groups, torsion groups, Burnside groups, approximate groups, Eliahou and Kervaire; excerpts only). No claim of priority.

**Trust.** Olson's theorem; Breuillard, Green and Tao, arXiv 1110.5008v2, Corollary 1.7; Eliahou, Kervaire and Plagne (Optimally small sumsets in finite abelian groups, J. Number Theory 101, 2003), for `|A+B| <= 2k-1`; the prime number theorem; the embedding theorem of Higman, Neumann and Neumann; finite subgroups of free products and of HNN extensions are conjugate into a factor or into the base; the theorem of Adian and Rabin; Houghton's group `H_3` is finitely presented (Brown 1987); for the examples Minkowski's bound for finite subgroups of `SL_n(Z)`, and Adian's theorem that free Burnside groups of odd exponent at least 665 are infinite and have only cyclic finite subgroups.

**By computer.** `research/artifacts/smallest-product-sets.py` compares the formula for finite abelian groups with a complete search in five groups with 6 to 9 elements; checks for seven lists of orders that can be doubled that this formula gives the smallest order that is at least `k` (no search in groups there); and chooses 16 primes for each of six numbers `u`. All tests pass (16 December 2026).

**Open.**

1. Is there a finitely presented group with `L(G)` infinite? It would be an infinite finitely presented group in which all elements have finite order and the finite subgroups have bounded orders. The infinite finitely presented periodic group of OpenAI (preprint, 23 September 2026) has `L(G) = 1`, since it contains infinite elementary abelian 2-groups.
2. How fast does `m_G(k)/k` tend to infinity in a free Burnside group `G` of rank at least 2 and large odd exponent `n`? The proof here gives no rate. With the theorem of Coulon and Steenbock and a theorem of Tao one gets `m_G(k) >= c k^(1+d)` for some `d > 0`. Cosets of a cyclic subgroup give `m_G(k) <= k^2/n` if `n` divides `k`. Is `m_G(k) >= c k^2`? (Here `c > 0` may depend on `n`.)
3. Let `G` be finitely generated, and let only sets `A` count that contain 1 and generate `G`. If the finite subgroups of `G` are bounded and `G` is not virtually cyclic, is the lower limit of `|AA|/|A|` at least 3? For `Z^d` it is `d + 1`, by a lemma of Freiman. For the product of `Z` with the free product of `Z/2` and `Z/3` it is at most 7/2. For torsion-free groups a sharper statement is conjectured in arXiv 2607.11194v1 (Conjecture 6.3). Which numbers occur?
4. In a unimodular locally compact group that is not compact measure the sets instead of counting them. In `R^d` the number is `2^d`. Are there other values besides 1, 2, 4, 8, ... and infinity? For connected groups the inequality of Jing, Tran and Zhang (A nonabelian Brunn-Minkowski inequality, arXiv 2101.07782) is the place to start.
