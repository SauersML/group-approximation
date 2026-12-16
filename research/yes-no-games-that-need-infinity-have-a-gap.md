---
rg: 2
id: yes-no-games-that-need-infinity-have-a-gap
kind: claim
title: If infinite entanglement wins a yes/no game by a margin, no finite-dimensional piece can be cut out of a best strategy cheaply; the margin is a lower bound for the price
distinct_from:
  yes-no-games-tame-graphs-are-minor-closed: that is about the graph of a game; this is about the operators in a best strategy, for every graph.
  four-yes-no-questions-do-not-need-infinity: that uses growth and a theorem on nuclear C*-algebras; here the step from growth to matrices is a special case with a direct proof.
---

**In plain words.** Take a best strategy for a game, with infinitely much entanglement. Look at a finite-dimensional piece of it. The piece is not closed: the operators of the strategy lead out of it. The theorem says that if finite strategies are worse by a margin, then *every* finite piece leaks, and the leak per dimension is at least a fixed multiple of the margin. The multiple depends only on the size of the payments. A best strategy that needs infinity is an expander.

Yes/no games, `F`, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`. Put `R_i = |b_i| + Σ_j |r_ij|`.

## Statement

Let `X_1, ..., X_n` be symmetries in a von Neumann algebra with a faithful normal tracial state `τ` and `F(X) = v_inf`. Such symmetries exist for each game. Let `N` be the von Neumann algebra that they generate. It acts on the Hilbert space `L^2(N, τ)` by left multiplication. Then for every projection `e ≠ 0` of finite rank on `L^2(N, τ)`

    v_inf - v_fin  ≤  (4 / rank e) Σ_i R_i |(1 - e) X_i e|_HS^2,

where `|.|_HS` is the Hilbert-Schmidt norm.

**Consequences.**
1. If there are projections `e_k` of finite rank with `|(1 - e_k)X_ie_k|_HS^2 / rank e_k -> 0` for all `i`, then `v_fin = v_inf`.
2. Let `V_k` be the linear span of all words of length at most `k` in `X_1, ..., X_n`. If `dim V_k` grows more slowly than every exponential function, then `v_fin = v_inf`.

Consequence 2 is known: Gao, Yu and Zhi (arXiv:2612.09484, Lemma 3.3) derive it, for every tracial strategy, from a theorem of Kirchberg and Vaillant on nuclear C*-algebras. The proof here is direct, but it works only for best strategies.

**Who can use this.** Whoever looks for a small game that needs infinity can discard every candidate whose best strategy has arbitrarily cheap finite pieces; one cheap piece bounds the margin. Whoever wants to prove that a game does not need infinity only has to find such pieces.

**Status of novelty.** One web search on 2026-12-16 found no earlier version. Spectral gaps are used for the stability of games by M. de la Salle, arXiv:2204.07084, in another direction: there a gap is assumed and gives rigidity.
