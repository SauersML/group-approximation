---
rg: 2
id: stw99-problem-lxviii-robert-trace-cone
kind: claim
title: W-stabilized nuclear algebras are determined by their tracial cone (STW Problem LXVIII, Robert)
root: true
distinct_from:
  stw99-problem-lxix-null-homotopic-nccw: that asks for 1-NCCW inductive limit structure of W-stabilizations of ideal-preservingly null-homotopic algebras; this asks whether the tracial cone is a complete invariant of the W-stabilization for ALL separable nuclear algebras, and the two form the existence/uniqueness halves of the same program.
artifacts:
  - research/artifacts/stw99-structural-cu-cluster-2026-08-30.md
  - research/artifacts/stw99-late-band-audit-2026-08-31.md
---

**ESTABLISHED (2026-12-16)** by `stw68-trace-cone-via-openai`. The answer is yes, by OpenAI, [*The trace cone classifies Razak–Jacelon stabilizations*](https://github.com/openai/math/tree/main/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026), 25 September 2026. What follows was written before we knew this.

**Problem LXVIII of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(Robert).  For separable nuclear `A`, does the isomorphism class of
`A ⊗ W ⊗ K` depend only on the cone of lower semicontinuous tracial
weights of `A`?

## Attempts

* `W`-stabilization kills `K`-theory and, in the simple case, the result is
  known: the stably finite case follows from classification of
  `KK`-contractible stably projectionless algebras, and the traceless case
  gives `O_2 tensor K`.  More generally STW already record a positive answer
  for every separable nuclear traceless algebra.  Rordam's theorem makes
  `A tensor W tensor K` `O_infinity`-stable, hence `O_2`-stable, and the cone
  of extended lower semicontinuous traces still records the ideal lattice;
  Kirchberg--Gabe `O_2`-stable classification then applies.

* The unresolved content is therefore mixed nonsimple structure, already
  present for one proper nonzero ideal when finite and traceless pieces
  interact.  A counterexample cannot be obtained merely by inserting a
  traceless ideal and declaring it invisible: the extended trace cone has
  the ideal-generated infinite weights described by STW, and the purely
  traceless case is classified.  The live task is an ideal-related
  existence/uniqueness theorem for the mixed `W`-stabilized extension.
