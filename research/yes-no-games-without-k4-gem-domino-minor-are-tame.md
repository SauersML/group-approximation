---
rg: 2
id: yes-no-games-without-k4-gem-domino-minor-are-tame
kind: claim
title: If the graph of questions has no K_4, gem or domino as a minor, infinite entanglement never helps, and on each block of the graph 2x2 and Clifford matrices are enough
artifacts: [notes/small-quantum-games/chain-cone.py]
distinct_from:
  yes-no-games-tame-without-gem-domino-split-k4: that also allows K_4, by the theorem of Gao, Yu and Zhi.
  yes-no-games-tame-graphs-are-minor-closed: that has closure under minors and graphs without K_4 and C_5 minors; this allows long cycles.
  yes-no-games-on-cycles-do-not-need-infinity: that has a simpler formula for cycles and a proof without a computer; this treats a larger class of graphs.
---

Yes/no games, tame graphs, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

The *gem* is the 5-cycle with two chords that share a vertex. The *domino* is the 6-cycle with a chord that joins opposite vertices.

## Statement

1. Every graph that has none of `K_4`, the gem and the domino as a minor is tame.
2. More precisely, let `H` consist of two questions `u, v`, possibly the edge `uv`, any number of questions `w` that are joined to `u` and `v` only, and one path `u = 0, 1, ..., ℓ = v` with `ℓ ≥ 3`. Write `r_0` for the coupling of `uv` (0 if there is no edge), `b_w, r_uw, r_vw` for the data at `w`, and `r_1, ..., r_ℓ` for the couplings along the path. For `-1 ≤ c ≤ 1` put

       g(c) = r_0 c + Σ_w max(|b_w|, (r_uw^2 + r_vw^2 + 2 r_uw r_vw c)^{1/2}),
       E(c) = max Σ_i r_i <y_{i-1}, y_i>  over unit vectors y_0, ..., y_ℓ in R^{ℓ+1} with <y_0, y_ℓ> = c.

   Then `v_fin = v_inf = max( v_cl, max_c [g(c) + E(c)], max_c [g(c) + h_0] )`, where `v_cl` is the best value with signs and `h_0` is the best value of `Σ_{0<i<ℓ} b_i τ(X_i) + Σ_i r_i τ(X_{i-1}X_i)` (the path with the biases of its inner questions) when some inner question `j` gets a constant answer, the questions before `j` get answers that are functions of `X_u`, those after `j` functions of `X_v`, and `X_u, X_v` have trace 0. The number `h_0` is a maximum over finitely many choices.

**First open cases.** `K_4` is tame by a theorem of Gao, Yu and Zhi. The gem and the domino are tame by a different method, without a formula for the value: `yes-no-games-without-3-sun-split-k4-are-tame`. This leaves the 3-sun and `K_4` with one subdivided edge.

**Computer part.** One lemma, on four symmetries in a row, is a statement about two polyhedral cones in dimension 10. It is proved by an exact computation with integers (`notes/small-quantum-games/chain-cone.py`, a few seconds). The rest of the proof is by hand.

**Status of novelty.** Searches on 2026-12-16 (web and arXiv) found no earlier version. MathSciNet and zbMATH were not checked.

## Attempts

These were attempts to extend the proof of this page. Both graphs were settled later in another way (`yes-no-games-without-3-sun-split-k4-are-tame`).

- *Two long paths between `u` and `v`* (the domino). The proof uses that the current through the long path anticommutes with `X_u`, `X_v` and the path, so that the projection onto its kernel commutes with all questions. With two long paths there are two currents. Each one anticommutes with `X_u`, `X_v` and its own path, but nothing is known about it and the other path. The step breaks there.
- *The gem.* At the vertex of degree 4 four currents meet. Their sum is 0, but three of them can be independent.
