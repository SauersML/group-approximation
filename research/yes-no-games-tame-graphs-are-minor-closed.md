---
rg: 2
id: yes-no-games-tame-graphs-are-minor-closed
kind: claim
title: The graphs on which no yes/no game needs infinite entanglement are closed under minors, and include every graph with neither a K_4 nor a C_5 minor
distinct_from:
  tree-coupled-yes-no-games-do-not-need-infinity: that fixes the pattern of the coupling strengths, on any graph; this allows all strengths on certain graphs.
  infinity-needs-4-to-214-yes-no-questions: that counts questions; this looks at which pairs of questions are asked together.
  lcs-occurrence-two-qc-equals-q: that is about linear system games in which every variable occurs in two equations, where the graph has the equations as vertices; here the vertices are yes/no questions.
---

## Definitions

A *symmetry* is an operator `X` with `X = X*` and `X^2 = 1`. A *yes/no game* on a finite simple graph `H` with vertex set `V` consists of real numbers `b_i` (`i` in `V`, the *biases*) and `r_ij = r_ji` (`ij` an edge of `H`, the *couplings*). For a von Neumann algebra `M` with a faithful normal tracial state `τ` and symmetries `X_i` in `M` put

    F(X) = Σ_i b_i τ(X_i) + Σ_{ij edge} r_ij τ(X_i X_j).

Let `v_fin` be the supremum of `F` over all matrix algebras `M_d`, `d ≥ 1`, with the normalized trace, and `v_inf` the supremum over all `(M,τ)`. Always `v_fin ≤ v_inf`. The game *needs infinity* if `v_fin < v_inf`. The graph `H` is *tame* if no yes/no game on `H` needs infinity.

This is the synchronous two-player game in which the referee asks a pair of questions with one-bit answers and pays according to the answers: `v_fin` is its value for finite-dimensional synchronous strategies and `v_inf` its value for synchronous commuting-operator strategies (Paulsen, Severini, Stahlke, Todorov, Winter; Kim, Paulsen, Schafhauser).

## Statement

1. Every minor of a tame graph is tame. A graph is tame if and only if each of its blocks (maximal 2-connected subgraphs, bridges, isolated vertices) is tame.
2. If two vertices of `H` meet all edges of `H`, then `H` is tame. More precisely, if every coupling touches question 1 or question 2, then

       v_fin = v_inf = max( max_{s,t = ±1} [ b_1 s + b_2 t + r_12 st + Σ_{q≥3} |b_q + r_1q s + r_2q t| ],
                            max_{-1≤c≤1}  [ r_12 c + Σ_{q≥3} max(|b_q|, (r_1q^2 + r_2q^2 + 2 r_1q r_2q c)^{1/2}) ] ),

   and matrices of size at most 2 reach this value.
3. Every graph that has neither `K_4` nor `C_5` as a minor is tame.
4. Not all graphs are tame. So there is a finite, nonempty list of graphs such that a graph is tame if and only if it has none of them as a minor.

Part 4 uses the theorem of Robertson and Seymour and an example of J. Wang (`infinity-needs-4-to-214-yes-no-questions`).

**More tame graphs.** All cycles are tame (`yes-no-games-on-cycles-do-not-need-infinity`), and so is every graph without a `K_4`, gem or domino minor (`yes-no-games-without-k4-gem-domino-minor-are-tame`). `K_4` itself is tame by a theorem of Gao, Yu and Zhi (`four-yes-no-questions-do-not-need-infinity`). The gem and the domino are tame too, and every graph on the list in 4 has the 3-sun (a triangle with a triangle on each side) or `K_4` with one subdivided edge as a minor (`yes-no-games-without-3-sun-split-k4-are-tame`). Whether these two are tame is open; for the 3-sun see `yes-no-games-on-the-3-sun-and-frustration`.

**Consequence.** On a tame graph the value of a yes/no game with rational coefficients can be computed to any precision: finite strategies give lower bounds, and the hierarchy of Navascués, Pironio and Acín, with the synchronous condition added, gives upper bounds that converge to `v_inf`. For all graphs together no algorithm computes `v_fin`, not even up to one fixed, small enough error for games with `Σ|b_i| + Σ|r_ij| ≤ 1` (Cleve, Culf, Taller, arXiv:2607.06876, Corollary 6.15).

## Known before

- For `b = 0` no game needs infinity, on any graph (Tsirelson). So the biases matter. Cleve, Culf and Taller show how much: they pin one symmetry to be `1`, which is the same as biases, and get games whose value is undecidable up to a constant.
- Three questions, that is `H = K_3`: T. B. Russell, *Two-outcome synchronous correlation sets and Connes' embedding problem*, arXiv:1910.01696, Theorem 4.8; again J. Wang, arXiv:2611.02604, Theorem 3.1, for all contractions. Four questions, that is `H = K_4`: M. Gao, T. Yu and L. Zhi, arXiv:2612.09484, Theorem 3.1. They also show that `K_8` is not tame.
- Minors already occur in this subject in a different place: Paddock, Russo, Silverthorne and Slofstra, *Arkhipov's theorem, graph minors, and linear system nonlocal games*, arXiv:2205.04645.

**Status of novelty.** Searches on 2026-12-16 (web and arXiv, and the graph of this repository) found no earlier version of 1, of 2 for more than three questions, or of 3. MathSciNet and zbMATH were not checked.

## Attempts

- *Graphs of treewidth two, for instance the gem (a 5-cycle with two chords from one vertex).* Removing a vertex with neighbours `u, v` leaves a function of the joint law of `X_u` and `X_v`. Glueing the pieces back along an edge needs matrices in which the joint laws of several pairs are right at once. For one triangle this is the open question `pair-laws-of-three-symmetries-have-matrix-models`. The step breaks there. A positive answer would make every graph without a `K_4` minor tame. *Later the same day:* if only two sides of each triangle are used for glueing, two pair laws and one number are enough, and these can be copied (`two-pair-laws-of-symmetries-have-matrix-models`). This settles the gem. Triangles with three glued sides are still open.
