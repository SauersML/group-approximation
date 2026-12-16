---
rg: 2
id: infinity-needs-4-to-214-yes-no-questions
kind: claim
title: The smallest number of yes/no questions with which infinite entanglement beats all finite entanglement lies between 4 and 214
distinct_from:
  binary-lcs-perfect-qc-strict-qa-gap-exists: that is about linear system games, with a perfect infinite strategy and one player who answers several bits; here all answers are single bits, and no strategy is asked to be perfect.
  explicit-commuting-operator-separating-game: that is one game with a gap of one half and an unproved size estimate; this is about the number of questions, with no useful bound on the gap.
  yes-no-games-tame-graphs-are-minor-closed: that says which pairs of questions have to be asked.
---

Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

## Statement

Let `N` be the smallest `n` for which there is a yes/no game with `n` questions and `v_fin < v_inf`. Then

    4 ≤ N ≤ 214.

In the usual language: synchronous correlations with `n` questions and 2 answers satisfy `C^s_qa(n,2) = C^s_qc(n,2)` for `n ≤ 3`, and `C^s_qa(n,2) ≠ C^s_qc(n,2)`, `C_qa(n,2) ≠ C_qc(n,2)` for `n ≥ 214`.

**Credit.** Both bounds are other people's theorems. The lower bound is T. B. Russell, arXiv:1910.01696, Theorem 4.8. The upper bound is a reading of J. Wang, *Degree and arity of tracial separation for self-adjoint contractions*, arXiv:2611.02604, Theorem 6.1: a quadratic polynomial in 214 selfadjoint variables with normalized trace at least 3/4 on all matrix contractions and -1 at certain symmetries in a tracial algebra. That paper asks for the smallest number of variables of such a polynomial and proves the same bounds 4 and 214 for it; it does not mention games or correlations. The remark here is that Wang's polynomial is a yes/no game in disguise, and that it therefore gives, by number of questions, by far the smallest separating game we know. The explicit linear system game of Gao, Yu and Zhi, arXiv:2610.10248, has 1,417,152 questions for one player and 1,889,684 for the other. It has a perfect infinite strategy, which the game here does not claim.

That some finite `n` with `C^s_qa(n,2) ≠ C^s_qc(n,2)` exists was known before, from Russell's paper together with MIP* = RE (see the introduction of Cleve, Culf and Taller, arXiv:2607.06876). The new point is the explicit number.

**What is not said.** The coefficients of Wang's polynomial are so large that the gap, for payoffs between 0 and 1, is extremely small. Wang's proof is taken as given.

**Status of novelty.** Searches on 2026-12-16 (web and arXiv) found no statement of an explicit `n` with `C_qa(n,2) ≠ C_qc(n,2)`.
