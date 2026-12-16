---
rg: 2
id: szemeredi-theorem-for-all-countable-groups-citation
kind: route
title: "Import the Lean proof of multiple recurrence along IP*_r sets for cross-commuting actions of all countable groups (not run by us)"
target: szemeredi-theorem-for-all-countable-groups
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Szemeredi.Submission.mixed_both_orders` in [`Palomar/Solution.lean`](https://github.com/Sohail-Farhangi/Lean-Certificates/blob/4930976df077860976b66f8bd95c35a620d83f6a/Furstenberg%20correspondence%20for%20countable%20monoids%20and%20IP-r-star%20Szemeredi%20for%20countably%20infinite%20groups/LeanPool-Palomar/Palomar/Solution.lean) at commit `4930976df077860976b66f8bd95c35a620d83f6a`, with the definitions in `Szemeredi/Actions.lean`, `Szemeredi/Paper.lean`, `Szemeredi/Blocks.lean`, `Szemeredi/Common.lean`, `Szemeredi/MixedDefs.lean` and `Szemeredi/Hull.lean`. The project is for Lean 4.36.0-rc1.

**From the Lean statement to the claim.** For every `k : ℕ` and every real `δ > 0` the theorem gives `r > 0`, `ε > 0`, `η > 0` and further constants, before any group is chosen. Then for every countable group `G`, every measurable space `X`, every `C : CrossActions k G X`, every measurable `A` with `δ ≤ μ(A)` and every `t ≤ ε` the set `above (C.correlation A) t` has the property `BothOrders`.

- `CrossActions k G X`: a probability measure `μ` on `X` and maps `T i g`, for `i` in `Fin k` and `g` in `G`, that preserve `μ`, with `T i 1 x = x`, `T i (g * h) x = T i g (T i h x)`, and `T i g` and `T j h` commute for `i ≠ j`.
- `C.correlation A g`: the measure of the set of all `x` such that `C.cumulative j g x` is in `A` for `j = 0, ..., k`. Here `C.cumulative j g` is the composition of the maps `T i g` with `i < j`, in increasing order. This is `P_j(g)`, and the measure is `c_A(g)`.
- `above c t`: the set of all `g` with `t < c g`. Take `t = ε`.
- `BothOrders` contains `Rich`, and `Rich` contains `IPstar r N` and `η ≤ dmp N`.
- `IPstar r N`: for every list of `r` elements of `G` the product of some nonempty sublist, in the order of the list, is in `N`. This is `IP*_r`.
- `dmp N`: the supremum of the measures that invariant probability measures on the hull of `N` give to the set of points whose coordinate at 1 is true. This is the density of the paper (Definition 2.1), which writes the maximum; the maximum exists, because these measures form a nonempty compact set.

This is the claim for all countable groups `G`, in particular for the infinite ones.
