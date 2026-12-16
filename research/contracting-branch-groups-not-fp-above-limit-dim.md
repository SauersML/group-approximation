---
rg: 2
id: contracting-branch-groups-not-fp-above-limit-dim
kind: claim
title: A contracting weakly regular branch group whose limit space has dimension m is not of type FP_(m+1) over the rationals
distinct_from:
  fp-group-of-intermediate-growth-exists: that is the open existence question; this only shows that contracting branch groups fail a finiteness property that depends on the dimension of the limit space
---
**ESTABLISHED (2026-12-16).** Proof: `contracting-branch-groups-not-fp-above-limit-dim-proof`, read by one fresh reader. No novelty is claimed: one web search with
topic words and a look through our own graph found no earlier statement.

**In plain words.** The famous groups of intermediate growth have limit spaces of dimension one. That alone forces
infinitely many relations.

`X` is a finite alphabet with at least two letters. `G <= Aut(X*)` is finitely generated, self-similar and contracting.
`m` is the covering dimension of its limit space (finite, by Nekrashevych). For `k in Aut(X*)` and a word `v` let `k@v`
be the automorphism that acts as `k` on the subtree `vX*` and trivially elsewhere.

`G` is *weakly regular branch over* `K <= G` if `K != 1` and `k@x in K` for all `k in K`, `x in X`.

**Theorem.** Let `G` be weakly regular branch over a subgroup `K` that is not locally finite. Then `G` is not of type
`FP_{m+1}` over `Q`. In particular `G` is not of type `F_{m+1}`, and never of type `F_infinity`.

For `m = 1` this says: not of type `FP_2` over `Q`, so not finitely presented.

## What it does not say

- For `m >= 2` it does not exclude finite presentation. We know no weakly regular branch contracting group with `m >= 2`
  on which the statement was tested.
- For finitely generated, contracting, semi-fractal, regular branch groups Bartholdi, arXiv:math/0007062, Theorem `notfp`,
  states more: they are not finitely presented. Weakly branch groups and the statement over `Q` are not covered there.
- For `m = 1` compare Nekrashevych, arXiv:2304.11232, Theorem `onedimfinpres`: a finitely presented, faithful, contracting,
  self-replicating group with a limit space of dimension 1 is `Z` or infinite dihedral.

## Examples

- First Grigorchuk group, Gupta-Sidki group, Basilica group: `m = 1`, so not of type `FP_2` over `Q`.
- `Z^m` has a limit space of dimension `m` and is of type `F`. It is not weakly branch.
