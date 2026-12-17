---
rg: 2
id: o2-quasifree-flows-cocycle-conjugacy-classified
kind: claim
title: Distinct positive-parameter quasifree flows on the Cuntz algebra O2 are never cocycle conjugate
artifacts:
  - research/artifacts/stw99-lv-quasifree-flow-solution-2026-08-30.md
---

For irrational `λ, μ > 0`, the quasifree flows `α^{(λ)}, α^{(μ)}` on
`O_2` (`α^{(λ)}_t(s_1) = e^{it}s_1`, `α^{(λ)}_t(s_2) = e^{iλt}s_2`)
are cocycle conjugate if and only if `λ = μ`.  The separating
invariant is the unique KMS inverse temperature `β(λ)`, the root of

```text
e^{-β} + e^{-λβ} = 1,
```

which is strictly decreasing in `λ` and is recovered from the pair
(crossed product, dual flow) as the trace-scaling exponent of the dual
flow on the unique tracial ray.

This answers STW Problem LV
(`stw99-problem-lv-quasifree-flows-o2`) for plain cocycle conjugacy:
the classification is trivial — no two distinct parameters are
identified.  The plain question STW pose does not permit a rescaling of time.

**Corrected 17 December 2026.** If time may be rescaled, `β` no longer separates anything: running a flow at speed `c` divides `β` by
`c`, so any two of these flows can be brought to the same `β`. By Neagu's Theorem 3.12 (cited below), as the second AI reader
reports it, flows with generic ratios are then cocycle conjugate. An earlier version of this page suggested that only `λ` and
`1/λ` are identified in this way. That is wrong for generic `λ`.

**Known before (corrected 17 December 2026).** In this normalisation the answer is short: the KMS inverse temperature `β(λ)`
does not change under cocycle conjugacy, which is in A. Kishimoto's work of 2002, as a second AI reader found, and it
determines `λ`. The harder question is whether `β` is a complete invariant for all pairs of positive frequencies
`(L_1, L_2)` with irrational ratio. R. Neagu, *Generic classification of the quasi-free flows on the Cuntz algebra O_2*
(arXiv:2509.00829, 2025), proves this for generic pairs. For all pairs it is open as far as we know. So nothing here is claimed as ours. Record of the
second reading: `research-reviews/stw99-problem-lv-quasifree-flows-o2-second-reading.md`.
