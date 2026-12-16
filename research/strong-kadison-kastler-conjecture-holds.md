---
rg: 2
id: strong-kadison-kastler-conjecture-holds
kind: claim
title: "Two von Neumann algebras on one Hilbert space with close unit balls are conjugate by a unitary close to the identity (OpenAI)"
distinct_from:
  stw99-problem-xcix-z-stability-kadison-kastler: "that asks whether Z-stability of C*-algebras is open for the same distance; this is about von Neumann algebras and does not decide it."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Universal strong Kadison–Kastler stability*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Universal-strong-Kadison-Kastler-stability-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `d(M, N)` be the Hausdorff distance in operator norm between the closed unit balls of two algebras of operators on `H`. For every `ε > 0` there is `δ > 0` such that
for every complex Hilbert space `H` and all von Neumann algebras `M, N` on `H` that contain the identity of `H`, with `d(M, N) < δ` there is a unitary `u` with `u M u* = N` and `||u - 1|| < ε`.

**The question it answers.** The strong form of a conjecture of Kadison and Kastler (1972).

**What it gives us.** A von Neumann algebra has no small deformations: every von Neumann algebra close to `L(G)` on the same Hilbert space is a rotated copy of `L(G)`, with a tolerance that does not depend on `G`. So
`L(G)` is stable under small perturbations for every group `G`, also for groups whose almost representations by matrices are not close to true ones. So almost representations that are
not close to true ones leave no trace in the von Neumann algebras near `L(G)`.

**What it leaves open.** `stw99-problem-xcix-z-stability-kadison-kastler`. For C*-algebras the same statement is false. Johnson's examples, which the paper cites, exclude a
conjugating unitary close to 1. OpenAI, [*Close Separable C\*-Algebras Without Spatial Conjugacy*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Close-Separable-Cstar-Algebras-Without-Spatial-Conjugacy-October-5-2026/paper.pdf),
5 October 2026, gives for every `ε > 0` two unital separable C*-algebras at distance less than `ε` that no unitary conjugates: `close-separable-cstar-algebras-not-conjugate`.
