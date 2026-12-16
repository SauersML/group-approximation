---
rg: 2
id: yes-no-games-on-the-3-sun-and-bias-triangles
kind: claim
title: On the 3-sun infinite entanglement can win only if at some outer question the bias and the two couplings are the sides of a triangle
distinct_from:
  yes-no-games-on-the-3-sun-and-frustration: that shows that all three outer triangles are frustrated and that each pair has one angle; this adds a condition on the sizes of the bias and the couplings.
  three-subspaces-dimensions-copied-in-two-cases: that is the theorem on subspaces which is used here.
---

**In plain words.** An outer question on the 3-sun hears three voices: its own bias and its two neighbours. If one voice is louder than the other two together, at each outer question, then infinite entanglement does not help. So an outer question must be torn: no voice decides alone.

The 3-sun, `r_ij`, `s_ij`, `v_fin` and `v_inf` are as in `yes-no-games-on-the-3-sun-and-frustration`. Let `b_ij` be the bias of the outer question `ij`. This question *has a triangle* if `|b_ij|, |s_ij|, |s_ji|` are the sides of a triangle with positive area, that is, if each of the three numbers is less than the sum of the other two.

## Statement

Let a yes/no game on the 3-sun have `v_fin < v_inf`. Then:

1. `|b_ij| < |s_ij| + |s_ji|` for each of the three outer questions.
2. At least one outer question has a triangle.
3. Let `X_1, X_2, X_3` be the symmetries of the middle questions in a best strategy, in a factor that they generate. For a pair `ij` let `σ = 1` if `s_ij s_ji > 0`, and `σ = -1` otherwise. Then one of the two spaces `{X_i = 1, X_j = σ}` and `{X_i = -1, X_j = -σ}` is 0. If the outer question `ij` has no triangle and `|s_ij| ≠ |s_ji|`, one of the spaces `{X_i = 1, X_j = -σ}` and `{X_i = -1, X_j = σ}` is 0, too.

**Consequence.** If no outer question has a bias, then `v_fin = v_inf`, whatever the biases of the middle questions are.

**What it is good for.** Someone who looks for a small game that only infinite entanglement wins can leave out all games on the 3-sun without such a triangle. For someone who wants to prove that there is none, 3 removes one of the four commuting parts of each pair in the open question `three-subspaces-with-one-angle-per-pair`, and a second one for most pairs without a triangle.

**What is used.** `yes-no-games-on-the-3-sun-and-frustration` and part 2 of `three-subspaces-dimensions-copied-in-two-cases`, so also Horn's inequalities in II_1 factors.

**What is left open.** Games with three frustrated outer triangles and a triangle at some outer question.

**Status of novelty.** No separate search was made for this statement.
