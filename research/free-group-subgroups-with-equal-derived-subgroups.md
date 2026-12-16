---
rg: 2
id: free-group-subgroups-with-equal-derived-subgroups
kind: claim
title: "Two subgroups of a free group with the same nontrivial derived subgroup are equal; so if [R,R] is normal in a free group and R is not cyclic, then R is normal: Kourovka 11.124 (Tursunbaev)"
---
**Source.** Artur Tursunbaev, *Subgroups of free groups with the same derived subgroup*, [arXiv:2609.06755v2](https://arxiv.org/abs/2609.06755v2), version 2 of 25 September 2026, Theorem 1.1 and Corollaries 1.2 and 6.1.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 11.124 as solved by it. The route below writes the proof out in our words.

## Statement

`H'` is the derived subgroup of `H`. The free group and its subgroups may have any rank.

**Theorem.** Let `H` and `K` be subgroups of a free group `F` with `H' = K' ≠ 1`. Then `H = K`.

**Corollary.** Let `H` be a noncyclic subgroup of a free group `F`. Then `H` and `H'` have the same normalizer in `F`. In particular, if `H'` is normal in `F`, then so is `H`. For if `g` normalizes `H'`, then `(g^-1 H g)' = g^-1 H' g = H' ≠ 1`, so `g^-1 H g = H`.

## What it answers

- Problem 11.124 (V. E. Shpilrain): if `R` is a noncyclic subgroup of a noncyclic free group `F` and `[R, R]` is normal in `F`, is `R` normal in `F`? Yes.
- By the source this is also Problem F15 in a book by I. Kapovich, A. Myasnikov and V. Shpilrain.
- M. Auslander and R. C. Lyndon (1955) proved for normal subgroups `N` and `M` that `N' ≤ M'` implies `N ≤ M`. By the source M. J. Dunwoody (1965) showed that this fails if only `M` is normal.
