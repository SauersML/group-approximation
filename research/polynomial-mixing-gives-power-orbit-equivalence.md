---
rg: 2
id: polynomial-mixing-gives-power-orbit-equivalence
kind: claim
title: "Smooth transformations that mix at a polynomial rate and stretch at most polynomially are orbit equivalent to all odometers with cocycles in L^p for some p > 0; so the critical exponent of the square of the horocycle flow lies strictly between 0 and 1"
distinct_from:
  horocycle-square-orbit-equivalence-threshold: "That is the upper bound for one flow: no p above 7/8. This is the lower bound, for a class of smooth transformations: some p > 0."
  odometer-price-is-decided-by-names: "That is the exact criterion in terms of names. Here it is verified for smooth transformations."
---

**Status, 2026-12-16.** Proved in `polynomial-mixing-gives-power-orbit-equivalence-proof` from `odometer-price-is-decided-by-names`. Statement and proof were written by an AI agent. A second AI agent has read them and found them correct. No human expert has read them, and nothing was checked in Lean.

## Statement

**Theorem.** Let `M` be a compact manifold with a smooth probability measure `μ`, and `T` a diffeomorphism that preserves `μ`. Suppose there are constants `A, C, b > 0` and `r` such that for all `s >= 1`

- (G) `T^s` has Lipschitz constant at most `C s^A`;
- (D) `|∫ f · g∘T^s dμ - ∫ f dμ ∫ g dμ| <= C s^(-b) |f|_(C^r) |g|_(C^r)` for all smooth `f, g`.

Then there is a `p_0 > 0` such that for every `0 < p < p_0` the transformation `T` is `t^p`-loosely Kronecker (page `odometer-price-is-decided-by-names`). By the theorem of that page it is orbit equivalent to every odometer with both cocycles in `L^p`.

**Corollary.** Let `H` be the time-one map of the product of `k >= 1` horocycle flows on compact quotients of `PSL_2(R)`. There is a `p_0 > 0` such that `H` is orbit equivalent to every odometer with both cocycles in `L^p`, `p < p_0`. For `k >= 2` this is false for `p > 7/8` (page `horocycle-square-orbit-equivalence-threshold`). So for `k >= 2` the critical exponent of `H` lies strictly between 0 and 1.

## Why it is of interest

Between transformations of rank one no power below 1 is an obstruction, and with positive entropy no power is possible at all. The square of the horocycle flow is a classical flow of entropy 0 whose critical exponent lies strictly in between.

## Remarks

- No markers are needed: the cuts are at the times `kF`, and the cell of the starting point knows the whole block. This is where smoothness is used.
- `p_0` depends on the spectral gap and is far from the expected value `1/(3k - 2)`.
- The same proof works for each unipotent flow on a compact quotient with a spectral gap.

**What was searched.** The web searches named on `horocycle-square-orbit-equivalence-threshold`, on 2026-12-16. We found no earlier statement. MathSciNet and zbMATH were not searched for this page.
