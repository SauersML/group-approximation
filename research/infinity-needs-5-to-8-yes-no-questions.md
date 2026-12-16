---
rg: 2
id: infinity-needs-5-to-8-yes-no-questions
kind: claim
title: The smallest number of yes/no questions with which infinite entanglement beats all finite entanglement is 5, 6, 7 or 8 (Gao, Yu and Zhi)
distinct_from:
  infinity-needs-4-to-214-yes-no-questions: that has the older and weaker bounds 4 and 214.
  five-yes-no-questions-do-not-need-infinity: that is the first open case, five questions.
---

Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

## Statement

Let `N` be the smallest `n` for which there is a yes/no game with `n` questions and `v_fin < v_inf`. Then `5 ≤ N ≤ 8`.

**Credit.** This is Theorem 1.1 of M. Gao, T. Yu and L. Zhi, *Separating quantum models in the synchronous Tsirelson problem*, arXiv:2612.09484 (6 December 2026), in the language of games: `C^s_qa(4,2) = C^s_qc(4,2)` and `C^s_qa(8,2) ≠ C^s_qc(8,2)`. The authors have also formalized both parts in Lean. The question goes back to T. B. Russell (arXiv:1910.01696) and M. Mori (Math. Scand. 130, 2024).

**What is open.** The cases of five, six and seven questions. Section 5 of the paper mentions a proposed argument for a separation with six questions that the authors had not yet verified.
