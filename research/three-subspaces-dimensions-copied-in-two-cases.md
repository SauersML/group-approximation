---
rg: 2
id: three-subspaces-dimensions-copied-in-two-cases
kind: claim
title: The dimensions of three subspaces that meet pairwise at one angle can be copied by matrices if their sum is at most 1, or if the angles take up as much of the subspaces as possible
distinct_from:
  three-subspaces-with-one-angle-per-pair: that is the general open question; this settles two cases of it.
  three-subspaces-at-one-angle-generate-anything: that shows that the algebras in case 1 can be arbitrary; here only the dimensions matter.
---

**In plain words.** Three subspaces, each pair at one angle, in a space where dimensions are real numbers. The algebra behind them can be as wild as one likes. But in two cases the numbers are harmless: finite dimensions reach them, too.

Let `p, q, r` be projections in a von Neumann algebra `N` with a faithful normal tracial state `τ`, and let `α, β, γ` be in `(0, π/2)`. `R^ω` is an ultrapower of the hyperfinite II_1 factor. What happens there can be approximated in matrices.

## Statement

1. *(Small subspaces.)* Suppose that

       pqp = cos^2(α) p_1,   qrq = cos^2(β) q_2,   rpr = cos^2(γ) r_3

   with projections `p_1 ≤ p`, `q_2 ≤ q`, `r_3 ≤ r`, and that `τ(p) + τ(q) + τ(r) ≤ 1`. Then for every `ε > 0` there are matrices of some size, projections that satisfy the same equations, such that all six traces `τ(p), τ(q), τ(r), τ(p_1), τ(q_2), τ(r_3)` are right up to `ε`.
2. *(Full contact.)* Suppose that

       pqp = cos^2(α) p,   qrq = cos^2(β) q,   prp = cos^2(γ) p.

   Then there are projections in `R^ω` that satisfy the same equations and have the same traces as `p, q, r`.

The equations and the traces determine the joint laws of the three pairs.

**What is used.** Part 1 is elementary. Part 2 turns into a question on singular values of sums of three operators. It uses two theorems: Horn's inequalities hold in every II_1 factor (Bercovici, Collins, Dykema, Li, Timotin, arXiv:0805.4817, Theorem 0.2), and they decide which singular values rectangular matrices `A`, `B` and `A + B` can have (O'Shea and Sjamaar; in this form Fulton, Bull. AMS 37 (2000), Theorem 15).

**What it is used for.** Games on the 3-sun: `yes-no-games-on-the-3-sun-and-bias-triangles`.

**What is left open.** Subspaces with `τ(p) + τ(q) + τ(r) > 1` in which some pair is in contact on a part only.

**Status of novelty.** A short search on 2026-12-16 found no earlier version of this statement.
