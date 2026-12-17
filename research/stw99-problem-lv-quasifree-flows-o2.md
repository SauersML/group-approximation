---
rg: 2
id: stw99-problem-lv-quasifree-flows-o2
kind: claim
title: Classify the positive-parameter quasifree flows on the Cuntz algebra O2 (STW Problem LV)
root: true
artifacts:
  - research/artifacts/stw99-actions-classification-cluster-2026-08-30.md
  - research/artifacts/stw99-lv-quasifree-flow-solution-2026-08-30.md
  - research/artifacts/stw99-late-band-audit-2026-08-31.md
---

**Problem LV of Schafhauser--Tikuisis--White, arXiv:2506.10902.**
Determine when the quasifree flows `α^{(λ)}` on `O_2`
(`s_1 ↦ e^{it}s_1`, `s_2 ↦ e^{iλt}s_2`) are cocycle conjugate, for
irrational `λ > 0`.  For irrational `λ < 0` the flow is Rokhlin
(Kishimoto) hence unique; for `λ > 0` the crossed product is stably
projectionless with a unique tracial ray, and Dean: for GENERIC
irrational `λ > 0` it is `W ⊗ K` (open for all `λ`).

**ANSWERED as printed: cocycle conjugate iff `λ = μ`** — see
`o2-quasifree-flows-cocycle-conjugacy-classified` and the solution
dossier `stw99-lv-quasifree-flow-solution-2026-08-30.md`.  The independent
route `stw99-lv-via-dual-trace-scaling-spectrum` writes out the
dual-equivariant exterior-equivalence argument explicitly; it does not rely
on the false assertion that a particular KMS state is itself invariant under
cocycle perturbation.

**Known before (corrected 17 December 2026).** In this normalisation the answer is short: the KMS inverse temperature `β(λ)`
does not change under cocycle conjugacy, which is in A. Kishimoto's work of 2002, as a second AI reader found, and it
determines `λ`. The harder question is whether `β` is a complete invariant for all pairs of positive frequencies
`(L_1, L_2)` with irrational ratio. R. Neagu, *Generic classification of the quasi-free flows on the Cuntz algebra O_2*
(arXiv:2509.00829, 2025), proves this for generic pairs. For all pairs it is open as far as we know. So nothing here is claimed as ours. Record of the
second reading: `research-reviews/stw99-problem-lv-quasifree-flows-o2-second-reading.md`.

## Attempts

*Written before the answer. What it says about `λ ↔ 1/λ` after a rescaling of time is not a classification up to rescaling, see `o2-quasifree-flows-cocycle-conjugacy-classified`.*

* The natural invariant candidates: the crossed product with its dual
  trace-scaling flow (KMS data — the KMS`_β` structure of quasifree
  flows is classical and depends on `λ` through the Perron root
  equation `e^{-β} + e^{-λβ} = 1`, giving a `λ`-dependent inverse
  temperature).  Since cocycle conjugacy preserves the crossed
  product with its dual action AND rescales KMS temperatures only by
  flow rescaling — which is not available inside cocycle conjugacy
  for fixed parametrization — the unique `β(λ)` solving the Perron
  equation is a cocycle-conjugacy invariant.  `β(λ)` is injective in
  `λ ≥ 1` up to the symmetry `λ ↔ 1/λ` (relabelling the generators
  swaps them after time rescaling... which cocycle conjugacy does NOT
  permit, only conjugacy of reparametrized flows would).  Recorded
  conjecture: `α^{(λ)} ≃_{cc} α^{(μ)}` iff `μ = λ`, with `β(λ)` the
  separating invariant; completing it needs only the standard fact
  that KMS temperatures of the unique tracial ray transform trivially
  under cocycle perturbations — a finite verification against
  Kishimoto--Kumjian's KMS computation, flagged as the cheapest
  possibly-complete solution in this cluster.
