---
rg: 2
id: invsub-wermer-growth-condition-is-sharp
kind: claim
title: For every growth rate faster than all polynomials there is an invertible operator on l^2 with spectrum {1}, powers within that rate, and no nontrivial closed invariant subspace
---

**Statement.**

1. Let `ω(1), ω(2), ...` be positive numbers with `ω(n)/n^k → ∞` for every `k`. There is an invertible operator `V` on `l^2` with
   spectrum `{1}`, with `||V^n|| <= 1 + ω(|n|)` for all integers `n ≠ 0`, whose only closed invariant subspaces are `0` and `l^2`.
2. Let `η : (0,1] → [1,∞)` satisfy `r^k η(r) → ∞` as `r → 0` for every `k`. There is an operator `T` on `l^2` with spectrum `{0}`,
   with `||(λ-T)^(-1)|| <= η(|λ|)` for all small `λ ≠ 0`, whose only closed invariant subspaces are `0` and `l^2`.

**Why this is sharp.** J. Wermer, *The existence of invariant subspaces*, Duke Math. J. 19 (1952), 615-622, proved that an
invertible operator on a complex Banach space of dimension at least 2 with `||V^n|| = O(|n|^k)`, `|n| → ∞`, for some integer
`k >= 0` has a nontrivial closed invariant subspace. If the spectrum is one point `λ`, the Gelfand-Hille theorem gives
`(V-λ)^(k+1) = 0` (survey: J. Zemánek, <https://doi.org/10.4064/-30-1-369-385>). Likewise, if `T` has spectrum `{0}` and its
resolvent grows at most polynomially at 0, then 0 is a pole and `T` is nilpotent. So for one-point spectrum the hypothesis
`||V^n|| = O(ω(|n|))` is enough when `ω` is a polynomial, and is not enough for any `ω` that grows faster than all polynomials.
Functions `ω` that are polynomially bounded only along a subsequence are not covered by either statement.

**Limits.**
- For spectrum with more than one point, Wermer needs only `Σ log||V^n||/(1+n^2) < ∞`. The claim says nothing about that case.
- There is no conflict with A. Atzmon, Acta Math. 144 (1980), Theorem 1. He needs polynomial growth as `n → +∞` and allows
  `exp(c|n|^(1/2))` as `n → -∞`.
- D. Kmita and C. Lizama, arXiv:2612.20257, have a *contraction* with spectrum `{1}` and no invariant subspace. The resolvent of their
  example has infinite order. Their introduction says that a theorem of Atzmon gives a hyperinvariant subspace when
  `||(λ-Q)^(-1)|| <= M exp(c/|λ|)` near 0. That would contradict part 2, but their Section 7.1 states it only for *accretive* `Q`
  (`Re<Qx,x> >= 0`). So there is no conflict. It only shows that the operators of
  part 2 cannot be accretive when `η(r) <= M exp(c/r)`.
- The original papers of Wermer, Gelfand and Hille were not opened. Their statements were checked in Atzmon's paper and in Zemánek's survey.
