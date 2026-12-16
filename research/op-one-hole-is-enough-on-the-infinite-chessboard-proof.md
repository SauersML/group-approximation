---
rg: 2
id: op-one-hole-is-enough-on-the-infinite-chessboard-proof
kind: route
title: The hole finishes one ring after the other and carries the wrong parity out to infinity
target: op-one-hole-is-enough-on-the-infinite-chessboard
requires: [op-infinite-sliding-puzzles-reach-what-ends-allow, op-infinite-puzzle-groups-houghton-or-huge]
---

**Positions.** A *full position* is a bijection `T` from `V` to the set of tiles, a *position with hole `v`* is a bijection `α` from `V ∖ v` to the set of tiles. We name each tile by its starting vertex. So the starting position is the identity, and a play has the result `π` if and only if it ends in the full position `π^{−1}`.

**Tool.** Let `Δ` be an infinite 2-connected graph with finite degrees, `v` a vertex of `Δ`, and `σ` an even permutation of `Δ ∖ v` that moves only finitely many vertices. *Then a hole at `v` can realize `σ` by a finite closed walk in `Δ`.* This is Theorem 2 of op-infinite-puzzle-groups-houghton-or-huge for an infinite block; it follows from Wilson's theorem.

## The hole on its way out

Let `Γ` be a solid board with the sets `S_n`, and `e` an end. Let `C_n` be the component of `Γ ∖ S_n` that belongs to `e`. So `C_0 = Γ`, `C_0 ⊇ C_1 ⊇ …`, and all `C_n` are infinite and 2-connected.

**Lemma.** Let `α` be a position with hole `v` and `T` a full position. Suppose that for every `n` the set of all `u ∈ V ∖ C_n` with `u = v` or `α(u) ≠ T(u)` is finite. Then the hole can walk from `v` to the end `e`, such that it visits every vertex finitely often and the position at the end is `T`.

*Proof.* We construct finite walks one after the other. Before the `n`-th walk, `n ≥ 1`, the hole is in `C_{n−1}`, and all vertices outside `C_{n−1}` have the right tile, that is, the tile of `T`. This is true for `n = 1`. The `n`-th walk stays in `C_{n−1}`, brings the hole into `C_n`, and gives all vertices outside `C_n` the right tile.

First move the hole on a path in `C_{n−1}` to a vertex `w ∈ C_n`. Let `β` be the position now. It differs from `α` at finitely many vertices only. Let `P` be the set of all `u ∈ C_{n−1} ∖ C_n` with `β(u) ≠ T(u)`. It is finite. For `u ∈ P` let `u' = β^{−1}(T(u))` be the vertex where the tile that belongs to `u` is now. This vertex is not outside `C_{n−1}`, since the vertices there have their right tiles, and these are other tiles. It is not in `(C_{n−1} ∖ C_n) ∖ P` for the same reason. So `u' ∈ P ∪ (C_n ∖ w)`. There is a permutation of `C_{n−1} ∖ w` that moves only finitely many vertices and maps `u'` to `u` for all `u ∈ P`, and is the identity on `(C_{n−1} ∖ C_n) ∖ P`: we have to extend an injective map between finite sets. If it is odd, compose it with the exchange of two vertices of `C_n ∖ w` that are not among the `u'`. So we may assume that it is even. By the tool for `Δ = C_{n−1}` the hole can realize it by a closed walk from `w`. After that all vertices outside `C_n` have the right tile, and the hole is at `w ∈ C_n`.

All these walks together form a walk of the hole. After the `n`-th walk it stays in `C_n`. Every vertex is outside `C_n` for large `n`, because it lies in some `S_n`. So the walk visits every vertex finitely often, it goes to the end `e`, and every vertex `u` gets the tile `T(u)` after finitely many steps and keeps it. Every tile is `T(u)` for some `u`, so every tile moves only finitely often. ∎

If we run everything backwards, we get the same for a hole on its way in: *if `T` is a full position and `α` is a position with hole `v` as in the Lemma, then a hole can come in from `e`, such that the position `T` becomes the position `α` with the hole at `v`.*

## Theorem 1

Let `Γ` have only one end `e`. Then all `V ∖ C_n = S_n` are finite, because `C_n` is the only component of `Γ ∖ S_n`. So the condition of the Lemma is true for all `α` and `T`. Let a hole come in along a ray to its first vertex `v`. This gives a position `α` with hole `v`. By the Lemma the hole can go out such that the position at the end is `T = π^{−1}`. This is one passage with the result `π`. ∎

## Theorem 2

**At least so many.** Let `π` be the result of `k` passages one after the other. A walk that visits every vertex finitely often converges in both directions to an end, because it cannot go back and forth between two components of `Γ ∖ S_n` infinitely often without visiting `S_n` infinitely often. For an end `e` let `i_e` be the number of passages that come from `e`, and `o_e` the number of those that go to `e`. A hole that comes in from `e` brings one tile more into a neighbourhood `C` of `e` than out of it if it goes to another end: every time when the hole leaves `C`, a tile enters `C`, and every time when it enters `C`, a tile leaves `C`. So a passage from `e` to another end has `φ_e = −1`, a passage from another end to `e` has `φ_e = 1`, and all other passages have `φ_e = 0`. The number `φ_e` is additive for products. Hence `φ_e(π) = o_e − i_e`, and `i_e + o_e ≥ |φ_e(π)|`.

If `i_e = o_e = 0`, then all the holes together make only finitely many moves in a small neighbourhood of `e`, so `π` does not disturb `e`. So for each of the `z(π)` ends that are disturbed and have `φ_e(π) = 0` we have `i_e = o_e ≥ 1`. As each passage has one beginning and one end,

    2k = Σ_e (i_e + o_e) ≥ Σ_e |φ_e(π)| + 2z(π).

**So many are enough.** Choose numbers `i_e, o_e ≥ 0` as follows: if `φ_e(π) ≠ 0`, let `o_e = φ_e(π)`, `i_e = 0` or `i_e = −φ_e(π)`, `o_e = 0`, depending on the sign. If `φ_e(π) = 0` and `e` is disturbed, let `i_e = o_e = 1`. Otherwise let both be 0. If then all numbers are 0, let `i_e = o_e = 1` for one end `e`. The sum of the `i_e` is equal to the sum of the `o_e`; both are the number `k` in the theorem. So we can choose `k` pairs `(a_1, b_1), …, (a_k, b_k)` of ends such that every `e` occurs `i_e` times as first and `o_e` times as second entry.

For each `j` choose a *simple* passage from `a_j` to `b_j`: if `a_j ≠ b_j`, the hole walks along a double ray; if `a_j = b_j`, it comes in along a ray and goes back on the same ray. Let `s_j` be its result, and `τ = s_k⋯s_1` (first `s_1`). Then `φ_e(τ) = φ_e(π)` for all ends `e`. Let `ρ = πτ^{−1}`. So `φ_e(ρ) = 0` for all `e`, and `ρ` disturbs only ends that occur in the pairs, because `π` and `τ` do not disturb the others.

*Splitting `ρ`.* Let `D` be the set of all ends that occur in the pairs. Take `n` so large that the components of `Γ ∖ S_n` contain only one end each, and let `C(e)` be the one that belongs to `e`. If `e ∉ D`, all but finitely many vertices in `C(e)` are fixed by `ρ`. As `φ_e(ρ) = 0` for all `e`, there is a permutation `f` that moves only finitely many vertices such that `fρ` maps every `C(e)` to itself and is the identity on `S_n` and on `C(e)` for `e ∉ D`. So `ρ = f^{−1} ∏_{e ∈ D} ρ_e`, where `ρ_e` is the identity outside `C(e)`. We choose one end `e_0 ∈ D` and replace `ρ_{e_0}` by `f^{−1}ρ_{e_0}`. The product is now `ρ = ρ_{e_0} · ∏_{e ≠ e_0} ρ_e`, and every `ρ_e` moves only finitely many vertices outside each neighbourhood of `e`. We say that such a permutation *lives at `e`*.

*Moving the factors to their passages.* If a permutation lives at `e` and we conjugate it by an element of `G(Γ)`, the result lives at `e` again, because elements of `G(Γ)` fix all ends. For every `e ∈ D` choose a `j(e)` such that `e = b_{j(e)}` or `e = a_{j(e)}`. In the product `π = ρ_{e_0} ∏ ρ_e · s_k⋯s_1` we can move each factor `ρ_e` to the right, through some of the `s_j` and through other factors `ρ_{e'}`, where it is replaced by a conjugate. We move it until it stands directly to the left of `s_{j(e)}` if `e = b_{j(e)}`, and directly to the right of `s_{j(e)}` if `e = a_{j(e)} ≠ b_{j(e)}`. So

    π = q_k⋯q_1,   q_j = λ_j s_j μ_j,

where `λ_j` lives at `b_j` and `μ_j` lives at `a_j`, and some of them are 1.

*Each `q_j` is the result of one passage from `a_j` to `b_j`.* Let the hole of the simple passage `s_j` be at `v` at some moment. Let `α` be the position at this moment if the simple passage starts in the position `1`. The position at its end is `s_j^{−1}`. Start with the position `1`. We want to reach the position `q_j^{−1} = μ_j^{−1}s_j^{−1}λ_j^{−1}`. Let `α' = μ_j^{−1}α`, where `μ_j^{−1}` acts on the names of the tiles.

- *Way in.* The positions `1` and `α'` differ, outside a neighbourhood of `a_j`, at finitely many vertices only. Indeed, `1` and `α` differ only on the way of the hole from `a_j` to `v`, and `α(u) ≠ μ_j^{−1}(α(u))` only if the tile `α(u)` is moved by `μ_j`; outside a neighbourhood of `a_j` this happens for finitely many `u`. By the Lemma, run backwards, a hole can come in from `a_j` such that the position `1` becomes `α'` with the hole at `v`.
- *Way out.* The positions `α' = μ_j^{−1}α` and `μ_j^{−1}s_j^{−1}` differ only on the way of the hole from `v` to `b_j`. The positions `μ_j^{−1}s_j^{−1}` and `μ_j^{−1}s_j^{−1}λ_j^{−1}` differ only at vertices that are moved by `λ_j`. So `α'` and `q_j^{−1}` differ, outside a neighbourhood of `b_j`, at finitely many vertices only. By the Lemma the hole can go from `v` to `b_j` such that the position at the end is `q_j^{−1}`.

So `π` is the result of `k` passages. ∎

## The examples

For the chessboard let `S_n` be the square of all points with coordinates of absolute value less than `n`. Its complement is connected and 2-connected, and it has one end. The same works in `Z^d`, `d ≥ 2`, with cubes, and in the honeycomb with the union of all hexagons up to a given distance from a fixed one. For the ladder take the first `n` rungs to the right and to the left of the middle one, together with it. The two components are ladders that are infinite in one direction, and they are 2-connected. In all cases `S_0 = ∅`; for the ladder and the honeycomb the sets described here are `S_1, S_2, …`, beginning with the middle rung or the fixed hexagon alone.
