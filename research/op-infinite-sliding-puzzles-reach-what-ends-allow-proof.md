---
rg: 2
id: op-infinite-sliding-puzzles-reach-what-ends-allow-proof
kind: route
title: Swap two tiles with a small switch, balance the flow between the ends, and correct the board from the inside to the outside
target: op-infinite-sliding-puzzles-reach-what-ends-allow
requires: []
---

Notation is as in the claim. If `h` is a permutation of `V` and `A ⊆ V` is a set such that `hA` and `A` differ by a finite set, put

    φ_h(A) = |hA ∖ A| − |A ∖ hA|.

Then `φ_{gh}(A) = φ_g(A) + φ_h(A)` if both are defined, `φ_h(A ⊔ B) = φ_h(A) + φ_h(B)`, and `φ_h(A) = 0` if `A` is finite or `hA = A`.

## Step 1. What cannot happen

Let `π` be the result of a play.

**Ends.** Let `S` be finite and `C` a component of `Γ ∖ S`. A tile that starts in `C` and ends outside, or the other way round, is at a vertex of `S` at some time. Only finitely many tiles are ever at vertices of `S`. So `πC` and `C` differ by a finite set.

**Corridors.** Let `r_0, r_1, …` be a corridor. Only finitely many tiles are ever at `r_0`. So there is an `i_0` such that the tiles that start at `r_i`, `i ≥ i_0`, never visit `r_0`. They stay in the corridor and cannot pass each other, so `π` preserves their order. All but finitely many of the vertices `r_j` are at the end occupied by such tiles, because any other tile that ends in the corridor starts at some `r_i` with `i < i_0`, or visits `r_0`. An order-preserving bijection between two subsets of the natural numbers with finite complements is `i ↦ i + m` for all large `i`.

**(a) and (b).** On a ray or a line tiles cannot pass each other, so `π` preserves the order. So it is the identity on a ray and a shift on a line. By Step 2 every shift of a line occurs.

**(c).** Let `Γ` have only one end, let this end be bare, and let `Γ` not be a ray. Follow a corridor backwards as long as the vertices have degree 2. This stops, since `Γ` is not a line. It does not stop at a vertex of degree 1, since `Γ` is not a ray. So we get a corridor `c = r_0, r_1, …` where `c` has degree at least 3. The graph `F = Γ ∖ {r_1, r_2, …}` is connected, contains `c` and at least two neighbours of `c`, and it is finite, since otherwise it would contain a ray, and this ray would belong to a second end.

Let `n = |F|`. Call the tiles that start in `F ∖ c` *inner* and the others *outer*. There are `n − 1` inner tiles. Suppose that some outer tile enters `F ∖ c`. All these entrances go through `c`, so there are finitely many. Consider the first one; let it be of the tile `x`. Just before it, `x` is at `c`, and one of the `n − 1` vertices of `F ∖ c` is empty and no outer tile is in `F ∖ c`. So some inner tile `y` is in the corridor, at `r_i` with `i ≥ 1`. When `y` last left `F ∖ c`, the tile `x` was in the corridor and farther out, since it has never been in `F ∖ c`. After that both were in the corridor and could not pass each other. This is a contradiction. So the outer tiles stay in the corridor for all time and keep their order. At the end the `n − 1` vertices of `F ∖ c` are occupied, hence by the inner tiles, and the outer tiles fill the whole corridor in the old order. So `π` is the identity on the corridor.

## Step 2. Three plays

**The shift.** Let `…, l_{−1}, l_0, l_1, …` be a double ray, that is, an infinite path in both directions without repetition. Then `l_i ↦ l_{i+1}`, and the identity elsewhere, is the result of a play: the tile at `l_i` moves at time `1/2 − i/(2|i| + 2)`. This time decreases when `i` grows, so `l_{i+1}` is empty when the tile from `l_i` arrives.

In the same way all tiles of a ray `r_0, r_1, …` can move `n` steps outwards. This leaves `r_0, …, r_{n−1}` empty, and it can be undone later.

**The switch.** *Let `F` be a finite connected subgraph of `Γ`, let `c ∈ F` have at least two neighbours in `F`, and let `ρ = (c = r_0, r_1, …)` be a ray that meets `F` only in `c`. Then every permutation of `F ∖ c` is the result of a play in `F ∪ ρ`.*

Let `n = |F|`. First move all tiles of `ρ` outwards by `n` steps. Order the vertices of `F ∖ c` as `v_1, …, v_{n−1}` such that the distance from `c` in `F` does not increase. So `v_{n−2}` and `v_{n−1}` are neighbours of `c`. Now for `j = n − 1, n − 2, …, 1` move the tile at `v_j` on a shortest path in `F` to `c` and then along `ρ` to `r_j`. The path is free: its vertices in `F` are closer to `c`, so they come later in the order and are already empty, and `r_{j+1}, …, r_{n−1}` are the only places among `r_0, …, r_{n−1}` that are occupied. Now the tiles of `F ∖ c` stand in a queue at `r_1, …, r_{n−1}`, and `F` is empty.

For `2 ≤ k ≤ n − 1` we can exchange the tiles at `r_{k−1}` and `r_k`. Move the tiles at `r_1, r_2, …, r_k`, in this order, to `v_{n−k}, v_{n−k+1}, …, v_{n−1}`, each through `c` and then on a shortest path in `F`. The path is free, because only vertices earlier in the order are occupied in `F`. Then move the tile at `v_{n−2}` to `r_k` and after it the tile at `v_{n−1}` to `r_{k−1}`; both stand next to `c`. Then move the tiles at `v_{n−3}, …, v_{n−k}` back to `r_{k−2}, …, r_1`. So exactly the last two tiles are exchanged.

These exchanges generate all permutations of the queue. At the end move the queue back into `F ∖ c` and the tiles of `ρ` back. ∎

This proves the rest of (c).

**One after the other, infinitely often.** Let `P_1, P_2, …` be plays with results `π_1, π_2, …` such that every vertex is used by moves of only finitely many of them, and such that every tile comes to rest after finitely many of them. If we play `P_n` between the times `1 − 2^{1−n}` and `1 − 2^{−n}`, we get a play. The vertices are full at the end because each `P_n` leaves the board full.

## Step 3. Finite rearrangements

Call a board *good* if it is not a line, and if it does not have a bare end as its only end. (So a ray is not good.) *On a good board `C` every permutation that moves only finitely many tiles is the result of a play.*

It is enough to exchange any two tiles `a, b`.

*First case: `C` has an end `e` that is not bare.* Let `F_0` be a finite connected subgraph that contains `a` and `b`. There is a ray `u_0, u_1, …` in the end `e` such that `u_i` has distance `i` from `F_0` for all `i`. (Take vertices `x_1, x_2, …` on a ray in `e`, shortest paths from `F_0` to them, and a ray such that every initial part of it is an initial part of infinitely many of these paths. A shortest path from `F_0` to `x_j` does not come back to the vertices at distance at most `m` once it has left them. So for every `m` a tail of the new ray and almost all `x_j` lie in the same component outside this set.) As `e` is not bare, there is an `i ≥ 1` such that `u_i` has a neighbour `w` different from `u_{i−1}` and `u_{i+1}`. By the distances no other vertex of the ray is a neighbour of `u_i`, so `w` is not on the ray. Let `F` be spanned by `F_0`, `u_0, …, u_i` and `w`, and let `c = u_i`. It has the neighbours `u_{i−1}` and `w` in `F`, and the ray `u_i, u_{i+1}, …` meets `F` only in `c`. As `a, b ∈ F ∖ c`, the switch exchanges them.

*Second case: all ends of `C` are bare.* As `C` is good, there are at least two ends. As in Step 1 (c) follow a corridor of one end backwards. This stops at a vertex `c` of degree at least 3, since `C` is neither a line nor a ray. Let `c = r_0, r_1, …` be this corridor. The graph `C' = C ∖ {r_1, r_2, …}` is connected and infinite, and `c` has at least two neighbours in it. For any two vertices `a', b' ∈ C' ∖ c` there is a finite connected `F ⊆ C'` that contains them, `c`, and two neighbours of `c`. So the switch exchanges the tiles at `a'` and `b'`. Now let `σ` be the shift along the double ray that comes in through the corridor, `… r_2, r_1, c`, and goes on along a ray in `C'` that starts at `c`. For large `N` the vertices `a' = σ^N(a)` and `b' = σ^N(b)` are in `C' ∖ c`. So shift `N` times, exchange the tiles at `a'` and `b'`, and shift back. This exchanges `a` and `b`. ∎

## Step 4. All rearrangements

Let `Γ` be a board as in (d). So `Γ` is good. Let `π` satisfy the conditions on ends and on corridors. The permutations that satisfy them form a group, and by Step 1 it contains the results of all plays.

**Choice of finite sets.** There are finite sets `∅ = S_0 ⊆ S_1 ⊆ …` with union `V` such that every component of `Γ ∖ S_n` is infinite and not a line. Indeed, let a finite set be given. Its complement has finitely many components. Add the finite ones, and add one vertex of every component that is a line; this leaves two rays of it.

A component `C` of `Γ ∖ S_n` is itself a board. Its ends are ends of `Γ`, and they are bare in `C` if and only if they are bare in `Γ`. So either `C` is good, or it has only one end, and this end is bare. In the second case we call `C` *closed*.

**Induction.** We construct plays `P_1, P_2, …`, where `P_{n+1}` has moves only outside `S_n`. Let `g_n` be the result of `P_1, …, P_n` together, and `h_n = πg_n^{−1}`. We want for all `n`:

- `h_n` is the identity on `S_n`;
- `h_nC = C` for every component `C` of `Γ ∖ S_n`;
- `h_n` is the identity on every closed component of `Γ ∖ S_n`.

For `n = 0` this is true: `g_0 = 1`, `h_0 = π`, and the only component is `Γ`, which is good.

Let `P_1, …, P_n` be given. We look at the finitely many components `C` of `Γ ∖ S_n` one after the other. If `h_n` is the identity on `C`, there is nothing to do. Otherwise `C` is good. Let `h` be the restriction of `h_n` to `C`, `S' = S_{n+1} ∩ C`, and let `C_1, …, C_k` be the components of `C ∖ S'`. They are components of `Γ ∖ S_{n+1}`. We need a play in `C` with a result `g` such that `h' = hg^{−1}` is the identity on `S'`, maps every `C_i` to itself, and is the identity on every closed `C_i`.

*Balance the flow.* As `hC = C` and `S'` is finite, `φ_h(C_1) + … + φ_h(C_k) = 0`. For `i ≠ j` there is a double ray in `C` that comes from an end of `C_i` and goes to an end of `C_j`. For its shift `σ` we have `φ_σ(C_i) = 1`, `φ_σ(C_j) = −1`, and `φ_σ(C_l) = 0` for the other `l`. So a product `τ` of such shifts has `φ_τ(C_i) = φ_h(C_i)` for all `i`. Put `h_* = hτ^{−1}`. Then `φ_{h_*}(C_i) = 0` for all `i`.

If `C_i` is closed, then all but finitely many of its vertices form a corridor, where `h_*` is a translation by some `m` far out. As `φ_{h_*}(C_i) = 0`, we have `m = 0`. So `h_*` moves only finitely many vertices of `C_i`.

*Correct the rest.* Let `D_i = h_*^{−1}(C_i)`. It differs from `C_i` by a finite set, and `|D_i ∖ C_i| = |C_i ∖ D_i|`. We define a permutation `f` of `C`. On `h_*^{−1}(S')`, and on `D_i` if `C_i` is closed, let `f = h_*`. If `C_i` is good, let `f : D_i → C_i` be a bijection that is the identity on `D_i ∩ C_i`. Then `f` moves only finitely many vertices. By Step 3 it is the result of a play in `C`. By construction `h_*f^{−1}` is the identity on `S'` and on the closed `C_i`, and it maps each `C_i` to itself.

So `g = fτ` is as required, since `hg^{−1} = h_*f^{−1}`. Let `P_{n+1}` consist of these plays for all components `C`. Then `h_{n+1}` has the three properties.

**The end.** Every vertex lies in some `S_n`, so only finitely many of the plays use it. For `y ∈ S_n` and `m ≥ n` we have `g_m^{−1}(y) = π^{−1}(y)`. So after the `n`-th play the tile `π^{−1}(y)` is at `y`, and it does not move any more, because the later plays do not use `S_n`. Every tile is of this form. So `P_1, P_2, …` one after the other form a play, and its result is `π`. ∎

## The example of Houghton's groups

A star of `n ≥ 3` corridors, or a line with one more vertex attached, has `n` ends (`n = 2` for the line), and all are bare. Outside a finite set the vertices form `n` rays. Permutations with the condition on corridors are translations far out on every ray, and they satisfy the condition on ends. If we put the finitely many other vertices at the beginning of one of the rays, we get exactly Houghton's group `H_n`.
