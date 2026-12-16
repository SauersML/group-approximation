---
rg: 2
id: yes-no-games-on-the-3-sun-and-frustration
kind: claim
title: On the 3-sun infinite entanglement can win only if all three outer triangles are frustrated, and then each pair of middle questions meets at one single angle, apart from parts where they commute
distinct_from:
  yes-no-games-without-3-sun-split-k4-are-tame: that shows that the 3-sun is one of the two smallest open graphs; this settles most games on it.
  three-subspaces-with-one-angle-per-pair: that is the open statement that would settle the remaining games.
---

**In plain words.** The 3-sun is a triangle of three questions with a further question on each side. A triangle of three questions is *frustrated* if the payments cannot all be won at once: say, two pairs are paid for equal answers and the third for different ones. Infinite entanglement has no chance on the 3-sun unless all three outer triangles are frustrated.

Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`. The 3-sun has the middle vertices `1, 2, 3`, joined to each other, and for each pair `ij` of them an outer vertex `ij`, joined to `i` and `j`. Let `r_ij` be the coupling of `i` and `j`, and `s_ij`, `s_ji` the couplings of the outer vertex `ij` to `i` and to `j`. The outer triangle at `ij` is *frustrated* if `r_ij s_ij s_ji < 0`.

## Statement

Let a yes/no game on the 3-sun have `v_fin < v_inf`. Then:

1. All three outer triangles are frustrated.
2. Let `X_1, X_2, X_3` be the symmetries of the middle questions in a best strategy, in a von Neumann algebra `N` with a faithful normal tracial state that they generate, and let `N` be a factor. (Such a best strategy exists.) Then for each pair `ij` the spectrum of `X_iX_j` lies in `{1, -1, e^{iθ}, e^{-iθ}}`, where `θ = θ_ij` in `(0, π)` is given by

       s_ij^2 + s_ji^2 + 2 s_ij s_ji cos θ_ij = (s_ij s_ji / r_ij)^2.

   If this equation has no solution, `X_i` and `X_j` commute.

**Consequence.** If the open statement `three-subspaces-with-one-angle-per-pair` is true, then the 3-sun is tame. If it is false, then for some `m` the sun `S(m)` with `m` outer questions on each side is not tame (`yes-no-games-no-k4-tame-iff-pair-laws-copy`).

**What is used.** `yes-no-games-that-need-infinity-have-a-gap`, and the theorem of Tits on words in Coxeter groups.

**Status of novelty.** No separate search was made for this statement.

## Attempts

- *The counterexample on `τ(BC)`* in `two-pair-laws-of-symmetries-have-matrix-models` does not point to a place where matrices fail. It shows that a certain upper bound is not reached by any tracial algebra. For two pair laws and one number, matrices reach everything that tracial algebras reach.
- *The remaining case.* There a best strategy has no current: the commutators cancel inside each outer triangle. Counting dimensions suggests that the algebra can then be large, so the growth argument of the proof does not apply. One can try to compare such a strategy with its neighbours: move the traces of `X_1, X_2, X_3` and ask when a strategy of the other kind takes over. This settles the games in which no outer question has a bias and couplings that are the sides of a triangle, for instance all games without biases at the outer questions (`yes-no-games-on-the-3-sun-and-bias-triangles`). An earlier version of this page had only an outline for small biases. The growth argument cannot settle the rest by itself, because three subspaces with fixed angles can generate algebras that contain anything (`three-subspaces-at-one-angle-generate-anything`).
