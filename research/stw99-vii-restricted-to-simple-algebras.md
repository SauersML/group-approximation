---
rg: 2
id: stw99-vii-restricted-to-simple-algebras
kind: claim
title: Simple separable nuclear stably finite C*-algebras are quasidiagonal (the heart of STW Problem VII)
root: true
distinct_from:
  stw99-problem-vii-blackadar-kirchberg: that is the full Blackadar-Kirchberg question for all separable nuclear stably finite algebras; this is its simple case, which is where the conjecture's content concentrates and which sits under IX(1) and hence under X(2).
artifacts:
  - research/artifacts/stw10-x1-refutation-hostile-audit-2026-08-30.md
---

**Status here, 2026-12-16: open.** With the UCT the answer is yes: Tikuisis, White and Winter, [arXiv 1509.08318](https://arxiv.org/abs/1509.08318), Corollary B. Without the UCT, for `A` such that `A ⊗ K` contains a nonzero projection, in particular for all unital `A`, the answer yes is Theorem 1.3 with Remark 13.12 of Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026. We could not follow one step of the proof in version 1 (Theorem 10.9, the use of Lemma 10.3), so we do not count this theorem as established here; it may well be true.

Every SIMPLE separable nuclear stably finite C\*-algebra is
quasidiagonal.  Recorded as its own target because the general
Problem VII reduces pressure onto it (non-simple algebras filter
through their simple subquotients in all known attacks) and because it
is exactly the case reachable from the trace problems: route
`stw99-ix1-implies-vii-simple`.

## Attempts

* *Earlier wording of this page (16 December 2026), replaced on the same day:* "This holds if `A ⊗ K` contains a nonzero projection, in particular for all unital `A`, by Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026, Theorem 1.3 and Remark 13.12 (`simple-nuclear-algebras-with-trace-are-quasidiagonal`). Open: simple algebras without projections in `A ⊗ K`."
* Under the UCT this is the Tikuisis--White--Winter theorem territory
  (with faithful traces supplied by simplicity + Blackadar--Handelman
  + Haagerup in the unital case).  The UCT-free route now runs
  X(2) ⟹ IX(1) ⟹ this, so the hyperfinite quasidiagonality problem
  dominates the entire simple case of Blackadar--Kirchberg —
  sharpening STW's "heart of the matter" remark into graph structure.
