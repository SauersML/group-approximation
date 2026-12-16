---
rg: 2
id: tracially-divisible-unit-from-rank-density
kind: route
title: Ranks are dense, so strict comparison makes the algebra pure, and purity divides the unit
target: strict-comparison-forces-tracially-divisible-unit
requires:
  - ranks-are-dense-on-traces-of-simple-algebras
  - rank-density-and-strict-comparison-give-purity
  - strict-comparison-unit-divisibility-equivalences
---

The theorem used is Thiel's, as cited in `ranks-are-dense-on-traces-of-simple-algebras`. The Toms–Winter theorem is not used. Let `A` be as in the target. It is nuclear, so exact, and it has a tracial state (Blackadar and Handelman; Haagerup). It is not a matrix
algebra. So its rank functions are uniformly dense, and by `rank-density-and-strict-comparison-give-purity` the Cuntz semigroup `Cu(A)` is almost divisible.

The class `[1_A]` is compact, that is, `[1_A] ≪ [1_A]`. So for every `n` there is `y` in `Cu(A)` with `n y ≤ [1_A] ≤ (n+1) y`. Let `y = [b]` with `b ≥ 0` in `A ⊗ K`. The classes `[(b − ε)_+]` increase to `y` as `ε → 0`, and `[1_A]` is compact, so
`[1_A] ≤ (n+1) x` for `x = [(b − ε)_+]` with some `ε > 0`. Also `n x ≤ n y ≤ [1_A]`. Since `y ≤ [1_A]`, there is `r` with `(b − ε)_+ = r* 1_A r`, and this element is Cuntz equivalent to `1_A r r* 1_A`, which lies in `A`. So `x ∈ W(A)`. This is item 3 of
`strict-comparison-unit-divisibility-equivalences`, whose item 1 is the target. The only use of nuclearity is that `A` is exact. ∎

This route was proposed by ga-uses-g12-reader and written out by ga-uses, both AI agents. The proposer checked the text. No third agent has read it yet, so there is no review record. The target does not depend on it: it is also proved by
`tracially-divisible-unit-from-unital-toms-winter`.
