---
rg: 2
id: stw99-problem-vi-qd-traces-gtr-one
kind: claim
title: Quasidiagonal traces force generalised tracial rank one for Q-stable algebras (STW Problem VI)
root: true
artifacts:
  - research/artifacts/stw99-master-ledger-2026-08-30.md
---

**Status here, 2026-12-16: open.** With the UCT the answer is yes (see Attempts). Without the UCT, for `A` of real rank zero, the answer yes is Theorem 1.2 of Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026, which even has tracial rank zero. We could not follow one step of the proof in version 1 (Theorem 10.9, the use of Lemma 10.3), so we do not count this theorem as established here; it may well be true.

**Problem VI of Schafhauser--Tikuisis--White, arXiv:2506.10902.**  If
`A` is unital simple separable nuclear `Q`-stable stably finite and
every trace on `A` is quasidiagonal, does `A` have generalised tracial
rank at most one?

## Attempts

* *Earlier wording of this page (16 December 2026), replaced on the same day:* "If `A` has real rank zero, the answer is yes, and even the tracial rank of `A` is zero, by Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026, Theorem 1.2. The assumption on the traces always holds, by Theorem 1.3 there (`simple-nuclear-algebras-with-trace-are-quasidiagonal`). Without real rank zero the paper proves a weaker approximation by one-dimensional pieces, not generalized tracial rank at most one. That case is open."
* Under the UCT this is the Gong--Lin--Niu / classification-era
  theorem (the TAS/TAI characterisation of classifiable `Q`-stable
  algebras with QD traces), so the problem is exactly a UCT-removal
  question: route `stw99-ii-implies-vi`.  Without the UCT the missing
  step is existence of tracially large AI-subalgebras, which the
  classification proof extracts from KK-existence against interval
  building blocks — the same UCT-existence wall as LVII; any
  UCT-free progress on existence theorems (post-Szabo uniqueness)
  hits VI first because `Q`-stability erases all torsion K-data,
  leaving `(K_0 ⊗ Q, traces, pairing)` where the `R^ω`-UCT problem
  (III) is the precise remaining obstruction.  Recorded: VI is
  sandwiched between II and III in strength on its invariant side.
