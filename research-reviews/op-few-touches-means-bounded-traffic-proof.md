VERDICT: correct
REVIEWER: few-ref-1
PROVER: op-fluids

sha256 of the files as I read them:

- `op-few-touches-means-bounded-traffic.md`: `aecb6211cd2990d618b6a2ae7efc134c65527e59211d026f6b2b0f9e2c3574f3`
- `op-few-touches-means-bounded-traffic-proof.md`: `08a3c95e3ab430b1291a01a3c6f2acb1239e919f37973411dff21914000149d2`
- `traffic.svg`: `2b2dd14aaccfac248e4a1420df4f798cf4f08a4d5d50b05330b0c230cedfca27`

The theorem and its proof are complete and right as they stand. The corrections below concern single sentences, the heading of the picture, and three places where a short reason is missing. None of them changes a step of the proof of the theorem.

## What I checked

I derived each step again and then compared it with the text.

**Part 1.** A tile comes to `v` exactly when the hole leaves `v`. The hole arrives at `v` as often as it leaves, because it comes from infinity and goes there. Each arrival and each departure is one slide that touches `v`. So `v` is touched exactly twice as often as a tile arrives there, and `n/2 + 1` is right. The number is per cell. Leaving out loops only removes cells from a path.

**Corollaries 1 to 3.** The numbers are right. In Corollary 2 a path that leaves `Q` has at least `R + 1` cells in `Q`, because one coordinate goes from at most `R` to `2R + 1`. For the quarter turn the distance is exactly `2 max(|a|, |b|)`. For Corollaries 2 and 3 see the corrections 1 and 2.

**1.1.** Wilson's theorem applies: `U` is a box with sides 4, or one side 8, so it is 2-connected, bipartite and no cycle, and it has at least 16 vertices. With `g(p) = p'` the permutation `g_0^{−1} g` fixes `p` and is even, and the closed walk comes first. The order of composition is right. The finiteness argument needs that the translations by multiples of 4 keep the colours, and they do.

**1.2.**

- *Order and conjugation.* With later steps on the left, `s_N … s_1 = G_N · ∏ G_i^{−1} s_i G_i` over the steps `χ` in the order of time. `G_i` takes the special cells of `b_0` to those of the present block and fixes all other cells. So the conjugate is `(q x)(r r')` in `b_0`.
- *One cycle.* The exchanges of `q` with `x_1, …, x_k, x_1` give `x_i → x_{i+1}` and leave the item at `q` in place, also for `k = 2`.
- *Parity.* `Σ(k + 1)` has the parity of `Σ(k − 1)`, which is the parity of `ρ`.
- *Small cases.* Several cycles that begin in one block are done one after the other, with the hole back at `p_b` each time. If `Ω` is a single block, the tour has only loops. Fixed points do not occur in it. `x_i` is never special, because `ρ` fixes the special cells.
- *Counting.* Each path is used in one loop only. Each visit of a path to a cell of `b` gives at most two steps `τ` at `b`, doubled by the way back. The bound `c_0(4d + 6 · 4^d) m` holds for each cell, not only on average.

**2.1.** Both statements are right. A given path that begins in `T` is used at most once for `λ_T`. For `λ'` it is used at most once as itself and at most once backwards. If the first return of `x` is `x` itself with `j ≥ 2`, then `λ_T` fixes `x` and `λ'` moves it; the text covers this too.

**2.2.** The key point is that `ρ_3` fixes `T_3`. I checked it separately: a cell `z ∉ T_2` that `ρ_3` moves has `λ^{−1}(z) ∈ T_2`, so `λ^{−1}(z) ∉ T_1`, so `z ∈ T_1`. The three sets with four cells exist, since 12 of the other 15 cells are needed. `ω_1` moves only cells of `T_3` and `ω_2` only cells of `T_1`, so each `ρ'_i` still fixes `T_i` and `s`. The load grows by at most `2 + 2`. `κ_i` moves only cells that `ρ'_i` fixes, and it is its own inverse.

**3.1.** For `d = 2`: `K_t` is a closed path with `8(R + t) + 4` cells, `N ≤ 8Rm`, and the bound `6m` is right. The highest level `2R − 1` still lies in `Λ(3R)`, on both sides of the cube. For any `d`: I counted the loads in (a), at most `3m` for each direction, and in (b), at most `δ` for each of the four straight pieces. The sum `3(d − 1)m + 8(2d − 1)m` is at most `19dm`. Lines, rays and faces do not get in each other's way, because all cells used in (a) lie on the rays of the line in question. The integral flow theorem is used rightly, with capacities at the cells. A cell that is both an `e_i` and an `f_j` does no harm.

**4.1.** `A_k` is finite, the inclusions (1) hold, and `π_k` is a permutation, because `A_k ∪ Y_k = π(A_k) ∪ X_k` with disjoint unions. The three parts of `Q^k_y` avoid `Λ_k` because of "last visit" and "first visit". `3 + C_3` counts each kind of path once.

**4.2.** I went through all cases for `w`, also `w = c_{k−1} ∈ A_k` and the case `k = 0` with `Λ_{−1} = ∅`. The cases for `w` exclude each other, because `A_{k−1} ∪ Y_{k−1} ⊆ Λ_k` and `c_{k−1}, c'_{k−1} ∉ Λ_k`. All walks avoid `Λ_{k−1}`: for `w ∈ A_k` this is exactly `w ∉ A_{k−1}`. The load is at most `2M + 4`.

**4.3.** `ρ_k` fixes all `w_i` with `i ≥ R_{k+1}`. So it permutes the other cells, and `π̃_{k−1}[R_{k+1}]` becomes `π̃_k[R_{k+1}]`. `Ω_k` is a union of blocks and connected for `d ≥ 2`. `s_k` is white. A cell is touched in at most the three stages `j − 2, j − 1, j`. The passage meets all conditions of the definition on the cited page.

**Cited pages.** They say what is claimed of them. "No translation is a product of finitely many rounds" is Theorem 3 of the page on lines, planes, trees and products. "One hole makes every rearrangement" is Theorem 1 of the page on the infinite chessboard, together with its statement that `Z^d` is solid.

**The picture.** The numbers are right for the paths that are described: 2 everywhere for the shift; `2r + 1` on the ring at distance `r` for the quarter turn (`8r` tiles, each on `2r + 1` of the `8r` cells); 1, 2, 3 in the row with the far pairs. The heading is not right (correction 6).

## Own programs

I wrote two programs. I did not use the author's test program.

1. *`d = 2`, from single slides to the passage.*
   - The small steps `τ`, `χ`, `κ` were found as real walks of the hole in one or two blocks and checked slide by slide. The longest has 250 slides.
   - Lemma 2.2, with the tour of 1.2 inside, was run on 120 random even permutations of random connected unions of up to 9 blocks. All results were right. The loads `m, 2m, 4m, 4m + 4` and the counts of the steps at each block stayed within the text's bounds. No cell was touched more than `429 m` times.
   - The stages 0 and 1 of 4.1 to 4.3 were run on a board with a hole, with `R_0, R_1, R_2 = 4, 20, 68`. The permutations were: the shift; the far pairs; rows that move by different amounts; a diagonal shift after a random mixing of 3 × 3 squares; and long pieces of rows that turn by one step, so with far jumps. For the third and fourth I used five random seeds each. The outflow was up to 91 tiles, and all four combinations of even and odd pieces occurred.
   - In every run the board after each stage was exactly `π̃_k[R_{k+1}]`, all walks lay where the text says, and the bounds `6m`, `9m` and `2M + 4` held. For the shift no cell was touched more than 8640 times in these two stages.
2. *3.1 (a) and (b) for `d = 3`, `R = 4`,* with a random mass 0 or 1 at each boundary cell, all ways added up one by one. All ways stay in `Λ(3R) ∖ Λ(R)`, the mass is uniform at the end, and all loads are far below the bounds (5.4 in total, the bound is 57).

Not tested: `d ≥ 3` for the tour and the passage, more than two stages, and the integral flow theorem.

## Weakest point

Section 4.2 carries the most weight: one permutation `ρ_k` has to repair the detours of stage `k − 1` and make those of stage `k`, without entering `Λ_{k−1}`. It is written very briefly, but it is complete, and my program confirms it for two stages in the plane. The constant `C_d` comes from "there are only finitely many cases" in 1.1. So the theorem says nothing useful about its size.

## Required corrections

1. **First page, Corollary 2, and its proof.** The page says "a reflection in a line", but the proof treats only `(a, b) ↦ (−a, b)`. On the page write: "a reflection in a row, a column or a diagonal". In the proof, after "it is `2|a|`,", insert: "for the reflection `(a, b) ↦ (b, a)` it is `2|a − b|`,". At the end of the proof add: "With another centre or a parallel line the permutation changes only by a translation, and Corollaries 1 and 3 apply."
2. **Proof, Corollary 3.** The example in Corollary 1 is given only in the plane, but Corollary 3 is for all `d ≥ 2`. Replace "By Corollary 1 the group contains `W(Z^d)` and is larger." by "By Corollary 1 the group contains `W(Z^d)`. It is larger: for `d > 2` take the example of Corollary 1 on the first axis."
3. **First page, third paragraph.** "the farther out, the longer the ways, and all of them are crowded" claims too much; Corollary 2 speaks about the sum, not about every way. Replace it by: "the farther out, the longer the ways, and there is not enough room for so many long ways."
4. **First page, "Permutation groups".** "one single hole can make all its elements" is true of every permutation of `Z^d`, so it does not describe this group. Replace it by: "its elements are exactly the rearrangements that one single hole can make with a bounded number of touches at each cell."
5. **First page, "Crowds and holes".** The tiles that flow out of the cube stay at their goals and do not come in again. The tiles that are led around are those that stood where the others arrive. Replace the sentence after the colon by: "for a while it leads the tiles that stand in the way outside a large cube around the cube, to the places that have become free."
6. **Picture, heading.** "How many tiles have to pass each square?" is wrong for the far pairs, since those tiles could also make detours, and it is not proved for the quarter turn. Replace it by: "How many tiles pass each square?" The text below the picture already says that the numbers belong to chosen paths.
7. **First page, credit to Ratner and Warmuth.** The description of their algorithm is right, but one point is missing. They bound the total by counting a constant number of moves for each location on an edge of the tree or of a cycle (page 133). So the idea of counting place by place is already there. After "optimal up to a constant factor." add: "They count a constant number of moves for each cell on an edge of the tree or of a cycle."
8. **Proof, 4.3, Stage `k`.** Lemma 2.2 needs a white cell `s`. After "because `d ≥ 2`." add: "The cell `s_k` is white, because `R_{k+1}` is divisible by 4."

## Optional remarks

- After the theorem: "equal up to a constant factor" uses that `n/2 + 1` is at most a constant times `n`. A cell that the hole visits is touched at least twice, so `n ≥ 2` and `n/2 + 1 ≤ n`. Half a sentence would do.
- For pupils: "rounds" in the third paragraph is not explained. "(in a round many pairs may swap at the same time)" would help. "Touch" could be explained there too: a slide touches the square that the tile leaves and the one that it enters.
- In 3.1 the letter `N` is used for the number of cells `e_i` and also in `4N`.
- In Section 0 one could say that `m` may be taken as a whole number. It is used in 3.1, for `4m` numbers on a level and for the whole-number capacities.
- "The expected statement was filed on this page before the proof was written": I saw an earlier version of the page that says this of itself. I did not check when it was filed.
- Open question 1 asks for a comparison of flows and cuts for many goods, with capacities at the cells. The question looks meaningful to me, and I found no answer. A pointer to that literature would help, for example to the node-capacitated form of the Okamura–Seymour theorem. I saw only an excerpt of that paper.
- The statements in open question 2 are right: part 1 is true on every board, and the count for the strip is right.

## Sources and earlier work

*Read:* Ratner and Warmuth 1990, pages 129 to 133. Theorem 4 there is a lower bound for the total number of moves: half the sum of the distances along the cycles, plus a spanning tree. Theorem 5 is the approximation, with a sketch of the algorithm. Spanning tree, carrying around a cycle, restoring on the way back, carrying a wrong exchange along, and recursion for cells of a cycle that lie on its own way are all there, as the page says. The special cells, the product of three factors, the detours around cubes and the infinite board are not there. Apart from correction 7 the credit is fair.

*Searched on 2026-12-16 on the web.* I read the result lists and excerpts, not the full papers. MathSciNet was not checked. Queries:

1. 15-puzzle infinite board one blank infinitely many moves permutations of Z^2 reachable
2. Ratner Warmuth (n^2-1)-puzzle approximation algorithm constant factor shortest solution improved sliding tokens grid
3. permutation routing on grid graphs congestion vertex-congestion paths infinite lattice permutations of Z^d group bounded displacement wobbling
4. "pebble motion" OR "sliding tokens" infinite graph one hole bounded number of visits per vertex permutation of tiles
5. group of permutations of Z^d with unbounded displacement paths bounded number through each vertex, generalization of wobbling group, Juschenko Monod
6. flow-cut gap multicommodity flow vertex capacities grid graph planar constant factor permutation demands
7. 15 puzzle infinite graph Wilson theorem locally finite graph hole escapes to infinity sliding puzzle countable permutations
8. Kornhauser Miller Spirakis pebble motion graphs permutation groups number of moves lower bound sum of distances constant factor one blank grid sorting
9. Parberry solving the (n^2-1)-puzzle real-time moves per tile Manhattan distance lower bound approximation; Goldreich graph-generalized 15-puzzle

The results were about finite boards, about routing on finite grids, or about groups of permutations with bounded displacement. We found no earlier statement of the theorem, and none of the group in Corollary 3.
