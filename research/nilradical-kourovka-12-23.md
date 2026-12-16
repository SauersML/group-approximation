---
rg: 2
id: nilradical-kourovka-12-23
kind: claim
title: A finite recurrence gives the index of permutability of the symmetric group S_n, and this index grows faster than every polynomial in n (Kourovka 12.23, partly algorithmic answer by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-12-23/),
[Lean theorem `K1223.kourovka_12_23`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem1223/K1223/Theorem.lean#L83),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/12.23.md).
Their record credits M. Gutsan for the question, D. S. Passman for earlier bounds, R. D. Blyth, D. J. S. Robinson and A. D. Robison for earlier results and computations, and A. Björklund, T. Husfeldt, P. Kaski and M. Koivisto for the recurrence over subsets.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement, and we followed the proof sketch by hand. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `p(S_n)` be the least `k ≥ 2` such that for all `x_1, …, x_k ∈ S_n` some permutation `σ ≠ 1` has `x_{σ(1)}⋯x_{σ(k)} = x_1⋯x_k`.

1. For `S ⊂ S_n` and `g ∈ S_n` let `b(S, g)` be 0, 1 or 2 according to whether no, exactly one or more than one ordering of `S` has product `g`. Then `b(S, g) = min(2, Σ_{a∈S} b(S∖{a}, a^{-1}g))` for `S ≠ ∅`, and `p(S_n) = d + 1`, where `d` is the largest size of a set `S` with `b(S, g) = 1` for some `g`.
2. If `M` is a finite set of positive integers with `Σ_{m∈M} m² ≤ n` and `lcm(M) ≥ k³`, then `p(S_n) > k`.
3. If `r³ ≤ n` and `(r + 1)k³ ≤ 2^r`, then `p(S_n) > k`.

By point 3 the index grows faster than every polynomial in `n`, at least like `2^{n^{1/3}/3}` up to a power of `n` (derived here).

## The question

Kourovka Notebook 12.23, M. Gutsan, 1992: *determine* `p(S_n)`. The answer is an algorithm and a lower bound, not a formula. The table in point 1 has `n!·2^{n!}` entries, so it is of no practical use beyond very small `n`. So we would call the question answered only in part.

## The idea

*Point 2.* For each `m ∈ M` take a square grid `(Z/m)²`, all disjoint, in the set of `n` points. Let `g_i` act on each grid by `(u, v) ↦ (u + 1, v + iu)`. The product of `g_0, …, g_{k-1}` in the order `σ` moves the origin of each grid to a point whose second coordinate is `Σ_j (k-1-j)σ(j)` modulo `m`. This number is less than `k³`, so the product knows it exactly. And it takes its extreme value only for the identity order, because twice the difference is `Σ_j (j - σ(j))²`. So the order of the factors can be read off from the product.

*Point 3.* Take `M = {1, …, r}` and use that `lcm(1, …, r) ≥ 2^r/(r + 1)`.

## What it means for us

- **More than asked:** the growth is faster than polynomial; before, Passman had `p(S_n) ≥ n + 1`.
- **Our pages:** none is touched.
- **Next question:** the true growth of `log p(S_n)`. From above there is an easy bound `p(S_n) ≤ n!` for `n ≥ 3` (our remark): in a tuple whose product determines the order the partial products are pairwise different, because a block with product 1 could be rotated or moved. We have not searched for a better one.
