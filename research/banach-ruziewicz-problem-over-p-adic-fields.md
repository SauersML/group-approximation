---
rg: 2
id: banach-ruziewicz-problem-over-p-adic-fields
kind: claim
title: "Over a p-adic field, bounded sets of equal measure with interior in dimension at least two are equidecomposable with measurable pieces, and Haar measure is the only invariant finitely additive measure (Orzechowski)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Kamil Orzechowski, [*Measurable equidecomposability and the Banach-Ruziewicz problem over locally compact non-Archimedean valued fields*](https://arxiv.org/abs/2611.34308), arXiv 2611.34308v1, 25 November 2026, Theorems A and B.

**Statement.** Let `K` be a number field with ring of integers `O`, let `K_p` be its completion at a finite place, and let `n ≥ 2`. The countable group `Γ`, the semidirect product of `K^n` with `SL_n(O)`, acts on `K_p^n` by affine isometries for the maximum norm.
1. Two bounded Haar measurable subsets of `K_p^n` with nonempty interior are `Γ`-equidecomposable with finitely many measurable pieces if and only if they have the same Haar measure.
2. Up to a constant factor Haar measure is the only nonzero finitely additive `Γ`-invariant measure on the bounded Haar measurable subsets of `K_p^n`.

**The question it answers.** Part 1 is a measurable form of the Banach-Tarski paradox over these fields; the author had proved the form without measurable pieces before. Part 2 is the analogue of the Banach-Ruziewicz problem. For `R^n` the answer is yes exactly for `n ≥ 3` (Margulis; Banach for `n ≤ 2`). By the paper both parts follow because the action is expanding.

**What it gives us.** The neighbour for Borel sets of the sphere is `borel-ruziewicz-problem-has-a-positive-answer`.
