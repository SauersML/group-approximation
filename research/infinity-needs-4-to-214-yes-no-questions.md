---
rg: 2
id: infinity-needs-4-to-214-yes-no-questions
kind: claim
title: The smallest number of yes/no questions with which infinite entanglement beats all finite entanglement lies between 4 and 214 (superseded, it lies between 5 and 8)
distinct_from:
  binary-lcs-perfect-qc-strict-qa-gap-exists: that is about linear system games, with a perfect infinite strategy and one player who answers several bits; here all answers are single bits, and no strategy is asked to be perfect.
  infinity-needs-5-to-8-yes-no-questions: that has the better bounds 5 and 8, by Gao, Yu and Zhi.
  explicit-commuting-operator-separating-game: that is one game with a gap of one half and an unproved size estimate; this is about the number of questions, with no useful bound on the gap.
  yes-no-games-tame-graphs-are-minor-closed: that says which pairs of questions have to be asked.
---

**Superseded.** M. Gao, T. Yu and L. Zhi, arXiv:2612.09484 (6 December 2026), prove `5 ≤ N ≤ 8`: see `infinity-needs-5-to-8-yes-no-questions`. The searches for this page had missed their paper. The statement below is true but weaker.

Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

## Statement

Let `N` be the smallest `n` for which there is a yes/no game with `n` questions and `v_fin < v_inf`. Then

    4 ≤ N ≤ 214.

In the usual language: synchronous correlations with `n` questions and 2 answers satisfy `C^s_qa(n,2) = C^s_qc(n,2)` for `n ≤ 3`, and `C^s_qa(n,2) ≠ C^s_qc(n,2)`, `C_qa(n,2) ≠ C_qc(n,2)` for `n ≥ 214`.

**Credit.** Both bounds are other people's theorems. The lower bound is T. B. Russell, arXiv:1910.01696, Theorem 4.8. The upper bound is a reading of J. Wang, *Degree and arity of tracial separation for self-adjoint contractions*, arXiv:2611.02604, Theorem 6.1: a quadratic polynomial in 214 selfadjoint variables with normalized trace at least 3/4 on all matrix contractions and -1 at certain symmetries in a tracial algebra. That paper asks for the smallest number of variables of such a polynomial and proves the same bounds 4 and 214 for it; it does not mention games or correlations. The remark here is only that Wang's polynomial is a yes/no game in disguise.

That some finite `n` with `C^s_qa(n,2) ≠ C^s_qc(n,2)` exists was known before, from Russell's paper together with MIP* = RE (see the introduction of Cleve, Culf and Taller, arXiv:2607.06876).

**What is not said.** The coefficients of Wang's polynomial are so large that the gap, for payoffs between 0 and 1, is extremely small. Wang's proof is taken as given.

**Status.** Not new: the theorem of Gao, Yu and Zhi is stronger.
