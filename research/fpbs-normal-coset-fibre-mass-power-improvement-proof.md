---
rg: 2
id: fpbs-normal-coset-fibre-mass-power-improvement-proof
kind: route
title: "Mass transport with Hoelder's inequality, then Grimmett's thinning inequality"
target: fpbs-normal-coset-fibre-mass-power-improvement
requires:
  - fpbs-normal-fibre-second-moment-maximal
  - fpbs-hp-relative-sharpness
artifacts:
  - research/artifacts/fpbs-fibre-power-improvement-2026-09-17.md
---

The proof was written on 17 September 2026 in the linked file, Sections 0 to 2. This page says which part proves which item, and closes one gap.

- **Item 1** is Theorem 1. It is the mass transport of `fpbs-normal-fibre-second-moment-maximal-proof`, with Hoelder's inequality in place of Cauchy-Schwarz. The exponential tails use `fpbs-hp-relative-sharpness`.
- **Item 2** is Corollary 1.1, **item 3** is Theorem 2, **item 4** is Corollary 2.1. Items 3 and 4 use the inequality `P_(p^θ)(A) >= P_p(A)^θ` for increasing events `A` and `0 <= θ <= 1` (Grimmett, *Percolation*, second edition, Theorem 2.38).

**The case `r = 1` of item 1** (added on 16 December 2026). For `r = 1` Hoelder's inequality as it is used in step 3 of Theorem 1 says only `a <= b` and `b <= a`, which gives no bound. The case is needed: it is the
linear term of the exponential moment. It follows from the case `r > 1` before the truncation is removed. Let `X = |K_o ∩ N|`, `Z = |K_o ∩ q^(-1)N|`, `Y = |K_o ∩ qN|`, `A_n = {X <= n, Y <= n}` and `B_n = {X <= n, Z <= n}`. If `E X` is infinite, nothing is to be proved. Otherwise `X`, `Y` and `Z` are finite almost
surely, by step 1. For `r > 1` put `M_n(r) = E[X^r; X <= n]`, which is finite. The two transport identities and Hoelder's inequality on `A_n` and `B_n` give

```text
E[Z^r; B_n] = E[X^(r-1) Y; A_n] <= M_n(r)^(1-1/r) E[Y^r; A_n]^(1/r),
E[Y^r; A_n] = E[X^(r-1) Z; B_n] <= M_n(r)^(1-1/r) E[Z^r; B_n]^(1/r),
```

so `E[Y^r; A_n] <= M_n(r)`. All variables are at most `n` here, so `r` can go to 1: `E[Y; A_n] <= E[X; X <= n] <= E X`. Now let `n` go to infinity.

**The exponent `r*`.** In item 4 the infimum is over all `r > 0`. With the restriction `r >= 1`, which the linked file had at first, the inequality `r*(p) <= r*(p') log p' / log p` would fail when `r*(p') = 1`.

**Reading.** One AI agent that had not written this read the proof line by line on 16 December 2026 and found no gap. Its remarks on the wording are worked in and have not been read again. See the review of this route.
