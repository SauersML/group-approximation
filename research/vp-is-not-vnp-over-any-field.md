---
rg: 2
id: vp-is-not-vnp-over-any-field
kind: claim
title: Over every field Valiant's classes VF, VBP, VP and VNP are all different (OpenAI)
---

**ESTABLISHED (literature import)** by `vp-is-not-vnp-over-any-field-citation`. The result is OpenAI's, not ours.

Let `F` be a field. For families of polynomials whose number of variables and degree grow polynomially let VF, VBP, VP be those with formulas,
algebraic branching programs and arithmetic circuits of polynomial size, and let VNP be the sums of VP families over all 0-1 values of some of the variables. Then

    VF < VBP < VP < VNP,   each inclusion strict, over every field `F`.

The examples are state sums, where each edge of a graph has `n` possible labels and each vertex a table: on a path (not in VF), on a complete binary tree (not in VBP), and on the
`n x n` grid (not in VP; circuit size at least `n^(c (log n)^(1/12))` for all large `n`).

**What it gives us.**

- The permanent has no arithmetic circuits of polynomial size over fields of characteristic different from 2, since it is complete for VNP there (Valiant). A companion paper
  of the same day gives explicit lower bounds for it.
- The hard examples are tensor networks on the grid, similar to the partition functions that we meet with groups acting on the plane (but there the number of labels is fixed, here it grows with the grid). On trees they are easy for
  circuits, on grids they are not: the shape of the graph decides.

**What it does not say.** It is not P against NP. It concerns formal polynomials and arithmetic circuits; a program that works with bits is not covered.

Source: OpenAI, *Paths, trees and grids separate Valiant's hierarchy*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026
