VERDICT: correct
REVIEWER: thrift-ref-1
PROVER: op-fluids

sha256 of the files as read, second round:

- claim, op-one-hole-need-disturb-no-cell-often: `5023a0f3a5c7a481b814bff2501e739c5daedc67610083f612cc8b28a654a441`
- proof, op-one-hole-need-disturb-no-cell-often-proof: `7bc7269ade0e05fc13fd0fca5e55dc22da43a42d5bb08200016ad05f248748a0`

Theorems 1, 2, 3 and the corollary are proved completely as written. In the first round I asked for four changes in sentences around the theorems on the claim page. They have been made, and nothing is open.

## Second round

I read both files again from the beginning and compared them with the first version.

- The four corrections stand in the text as I asked for them, and they are right. The statements of the theorems and of the corollary have not changed.
- *Proof, 1.4 (a).* The new sentence "The marked cell `v` lies on none of them" is right: only cycles whose cells were all unmarked have been exchanged, and `v` was marked before. So the domino `{v, t}`, which contains `v`, is still there.
- *Proof, Section 3.* "It comes from infinity and goes to infinity" now stands before the place where it is needed. The argument is complete in this order.
- *Proof, `requires`.* The page on frozen floors is there now. It gives the definitions for general boards. None of the three pages needs this one, so there is no circle.
- *Claim, second entry of `distinct_from`.* It now speaks of each single passage, which is what the corollary says.
- *The picture.* It is there now, and the new line under it is right: the board has 21 × 21 squares. I checked the numbers on the right side by hand. Every number above 2 stands on a white square, no white square has more than twice the number of its neighbours (the 8 stands on a square with 4 neighbours, the 6 at the left edge on one with 3), and the numbers on the black squares add up to 320, the number of moves in the caption, as they must. The numbers for the random journey on the left side, 60000 and 794, I have not recomputed.

## What I checked

### Theorem 1

**1.1.** The only domino at a white cell `v ≠ s` is removed only by a move to `v`. So up to the first arrival at `v` its partner is `N(v)`, and the arrival goes through `N(v)`. The cell `u` before it is `s` or was reached earlier than `v`, so the chain backwards ends at `s`. Right.

**1.2.** A white cell whose partner differs in `N` and `N'` has lost a domino, so the hole came to it, so it is in `V`. In the symmetric difference `s` and `s'` have degree 1 if they are different and degree 0 if they are equal, and all other cells have degree 0 or 2. A cycle has length at least 4, so `m ≥ 1`. The two labellings are consistent with this.

**The tour always has a legal next move.** Three things are true at every time, and I checked that each step keeps them:

1. a white cell that is not marked was never reached, so it still has its partner in `N`;
2. the white cells of a cycle are marked all at once, so each cycle is completely marked or completely unmarked;
3. an inner Explore moves the hole only to cells that were unmarked when it began and back along its own way, and it exchanges only cycles that were unmarked when it began.

From 3 the domino `{v, t}` in (a) and the domino `{v, N(c_0)}` in (b) are still there when they are needed, because they contain the marked cell `v`. The dominoes `{c_i, N'(c_i)}` that are already exchanged stay, because `c_i` is marked. The partner of `N'(c_i) = N(c_{i+1})` is still `c_{i+1}`, because the hole was not there. At the end of (b) the last black cell `N'(c_m) = N(c_0)` is a neighbour of `c_m` and has the partner `v`. So each move in (a), in (b) and on the path is legal, and what is restored and what is exchanged is exactly what 1.4 says. In (a) nothing on a cycle is damaged: `t = N(v')` is on a cycle only if `v'` is.

**1.5.** Each marked cell is explored: cells of kind (a), all `c_i` and all `p_i`. If `v` is marked and `v'` is unmarked at the end, the partner of `N(v')` was `v'` all the time, so Explore(`v`) would have marked it. So all of `V` is marked, and as cells on cycles are marked only in (b), all cycles are met.

**1.6, case by case.**

| cell | entry | moves during its Explore | leaving | together at most |
|---|---|---|---|---|
| kind (a) | 1 | `2(deg − 1)`, since `N(v)` leads to a marked cell | 1 | `2 deg` |
| `c_0, …, c_m` | 1 | `2(deg − 1)`, the same reason; `N(c_i) = N'(c_{i−1})` leads back to `c_{i−1}`, and `N(c_0)` to `v` | 1 | `2 deg` |
| `p_i`, `0 < i < l` | 1 | `2(deg − 1)` | 1 | `2 deg` |
| `p_l = s'`, `l > 0` | 1 | `2(deg − 1)` | 0 | `2 deg − 1` |
| `s`, `l > 0` | 0 | `2(deg − 1)`, since `N'(s)` leads to the marked `p_1` | 1 | `2 deg − 1` |
| `s`, `l = 0` | 0 | `2 deg` | 0 | `2 deg` |

For a cell of degree 1 (not `s`) this gives entry and leaving only, that is 2. For degree 2 one neighbour is left to explore, which gives 4. The moves of an inner Explore never touch `v`, because `v` is marked and is not the hole. The number of moves is `2` for each cell of kind (a), `m + 2 ≤ 2(m + 1)` for a cycle and `l` for the path, so at most `2(|V| − 1)`. A black cell `t` is used only by the entry of the one cell `v` with `N(v) = t` and by its return. If there are no moves at all, `V = {s}`, and the statement is true with 0 moves.

**By hand.** (i) `s` joined to `t`, and a square with white cells `a, b` and black cells `t, u`; `N` has `{t,a}, {u,b}`, `N'` has `{t,b}, {u,a}`. The tour is `s → a → b → s` through `t, u, t`: 3 moves, the bound is 4; `s` is touched twice, which is `2 deg(s)`. (ii) A star: `s` with `D` black neighbours, each with one more white neighbour, and `N' = N` after a visit everywhere. The tour makes `2D = 2(|V| − 1)` moves and touches `s` exactly `2D` times. So the count of the tour cannot be improved in general. (iii) A path with three white cells, the hole going from one end to the other: 2 moves, nothing to explore.

**By computer.** I wrote my own program from the text of the proof, with every move tested for legality. On about 200 000 random connected boards with two colours (up to 15 white cells, most of them not grids and with cells of degree 1, about a fifth of them trees) and random given moves the tour ended at `N'`, marked all of `V`, touched only cells that were touched before, and kept all three bounds. In a run of 108 017 boards, 9 783 had cycles to exchange, 942 at least two cycles, and 7 138 a cycle and a path together. The bounds `2 deg(v)` and `2(|V| − 1)` were attained often.

### Theorem 2

*The cutting is possible.* The moves `−e_k ≤ i < e_k` touch finitely many cells, each of these is touched for finitely many `i`, so `e_{k+1}` exists and can be taken larger than `e_k`. For `k = 0` the condition is empty.

*The number of stages.* The stages cover every integer exactly once, in the right order. If a cell is touched in the rings `k < l`, the condition for `k + 1` excludes `i < −e_{k+2}` and `i ≥ e_{k+2}`, so `l = k + 1`. Three rings are impossible for the same reason. So there are at most 2 rings, 4 stages, and `4 · 2 deg(v)` and `4 · 2` touches. For a journey with a first step there is one stage in each ring, which gives half of this.

*It is a passage by the definition.* Consecutive stages fit together, because Theorem 1 keeps the first and the last floor with a hole, including the place of the hole. Every cell is touched finitely often, so the new floors with a hole converge at each cell, and the limits can be read off at the ends of the stages. Some stages may become empty, if they begin and end with the same floor with a hole, but not all from some place on: the places of the hole at the ends of the stages leave every finite set, because each cell is touched only finitely often. So the new sequence is infinite in both directions.

I also cut several thousand long finite runs through strips of width 1 to 4 in this way by computer: never more than 4 stages at a cell, and all bounds held.

### Corollary

In `Z^d` the degree is `2d`, so `8 · 2d = 16d` and 8, that is 32 and 8 in the plane. Theorem 1 of the page on the plane is quoted correctly: a passage between any two floors for every `d ≥ 2`, with a white hole. In a strip the degree is at most 4. Theorem 2 of the page on strips is quoted correctly too: it gives the number of passages, and each of them is a passage in the sense used here. For passages with a black hole the colours are exchanged, and 32 is still a bound for all cells. The definitions for general boards are those of the page on frozen floors.

### Theorem 3

*The board.* `v = x_0` is white with `2 + (D − 2) = D` neighbours, `t_j` is black with 3, all others have 2. The board is connected and every edge joins two colours. `M` and `M'` cover every cell once.

*The passage.* From `x_{2i−2}` through `x_{2i−1}` to `x_{2i}` the hole leaves `{x_{2i−2}, x_{2i−1}}` behind, a domino of `M'`. At `v` the three moves `v → a_j → b_j → v` through `t_j, u_j, t_j` are legal and give `{u_j, a_j}` and `{t_j, b_j}`. This touches `v` exactly `1 + 2(D − 2) + 1` times.

*The lower bound.* Black hole: all white cells are covered at all times. If `{v, t_j}` is a domino, `a_j` and `b_j` both need `u_j`. So `t_j` and `u_j` are always the partners of `a_j` and `b_j`, the hole is never in `Q_j`, and a move that touches `Q_j` would have to begin in it. White hole: `{v, t_j}` is the only edge out of `Q_j`, so each way into `Q_j` begins with a move from `v` and each way out ends with a move to `v`. The hole is outside `Q_j` for all early and all late times, so for each `j` there are at least one of each. The first arrival at `v` cannot come from a square, because the hole can be in a square only after it was at `v`; in the same way the last departure does not lead into one. These `2(D − 2) + 2` moves are different, because each touches `v` as its beginning or as its end, not both. So `2D − 2` is right.

By computer, on the board cut off at `x_{−4}` and `x_4`, the least number of touches of `v` over all ways from `M` to `M'` with a white hole was 4, 6, 8, 10 for `D = 3, 4, 5, 6`, which is `2D − 2`.

### The text around the theorems

*What is known.* I read Section 4.1 and the appendix of arXiv:2508.18457. Theorem 10 is quoted correctly: for any graph with `n` vertices, if one odd matching can be reconfigured to the other, `O(n)` flips are enough. The procedure is a depth-first tour along an auxiliary forest; it switches a cycle when it meets it and restores the other edges when it goes back. The paper gives no bound for the single vertices and treats finite graphs. The sentence on Trémaux agrees with the literature. The four sentences that needed a change are listed below under the first round.

## Weakest point

The heart is the sentence in 1.4 that an inner Explore changes nothing on `C` and nothing at `v`. It is right, but it rests on the fact that a cycle is marked all at once and before the hole goes to it. If only the cells that the hole has reached were marked, a cell `c_i` could be entered from the side during the tour around `C`, and the tour could break. The proof does mark all of `C` first, so there is no gap.

## Required corrections

None.

## Corrections of the first round, all made

All four were on the claim page. The proof page needed none.

1. *Front matter, `distinct_from`, first entry.* "this bounds the number of touches by a constant, on every board, and so answers the first open question there" is not true for boards whose cells have more and more neighbours; Theorem 3 itself shows that there is no constant for all boards. Replace by: "this bounds the number of touches at each cell by 8 times the number of its neighbours, on every board, so by 32 in the plane, and so answers the first open question there."

2. *In plain words, second paragraph.* After "There is a thrifty way for every task … whatever the two floors are" the sentence "The same is true on every board, also on corridors, in space and on boards that look like trees." can be read as: there too every floor can be turned into every other. On corridors and trees this is false. Replace it by: "The same is true on every board, also on corridors, in space and on boards that look like trees: whatever one free square can do there at all, it can do in a thrifty way."

3. *Who can use it, second item.* "whether the number of touches gives a finer way to compare floors. It does not: with 32 touches at each cell everything is possible that is possible at all." says too much. Below 32 the smallest possible number may still differ from pair to pair, and 32 belongs to boards with at most 4 neighbours. Replace the item by: "*An answer to an open question.* On the page on the plane we asked between which floors there is a passage that touches every cell at most `n` times, for some `n`. The answer is: between all of them, in the plane already with `n = 32`, in `Z^d` with `n = 16d`. For smaller `n` we do not know it."

4. *Open question 3.* "the trail of the free square cannot be used in this way, because each round trip moves the tiles" gives a wrong reason: going back on the own trail restores numbered tiles too, and a round trip changes dominoes as well. What is missing there is 1.2. Replace the item by: "For sliding puzzles with numbered tiles going back on the own trail also restores everything. But the change that is wanted is a permutation of the tiles, and it does not split into disjoint round trips that the free square makes once each. How often must a cell be touched there?"

## Optional remarks

The five remarks of the first round have been taken up. One small thing is left. In the last paragraph of the proof, "There is also a move with which it comes to `v` for the first time", the word "it" has lost its noun, because the sentence before it now speaks of the cell `v`. "with which the hole comes to `v`" would be clearer. The meaning is not in doubt. If exactly these words are changed and nothing else, the proof page has the sha256 `d284fb7739d52692f04315b3d69d14bc0ad0d9225dcd31f13324be835dbba330`, and this review is valid for that version too.

## Sources and earlier work

Read: O. Aichholzer, S. Brenner, J. Dorfer, H. P. Hoang, D. Perz, C. Rieck, F. Verciani, *Flipping odd matchings in geometric and combinatorial settings*, arXiv:2508.18457v1 (Sections 1 to 4.1 and the proofs of Lemmas 7, 9 and Theorem 10). Seen only as search results: arXiv:2602.09573 (hardness of the diameter and the radius of flip graphs of odd matchings), arXiv:1904.06184 and arXiv:1907.01700 (reconfiguration of perfect matchings), arXiv:1902.02799 (dimers and monomers on Penrose tilings), arXiv:2403.07748 (with a remark on Trémaux and depth-first search).

Queries, on 2026-12-16:

- reconfiguration of near-perfect matchings one uncovered vertex flip graph diameter bipartite graph token sliding
- monomer in dimer covering depth-first tour local moves "Temperley" near-perfect matchings hole moves connectivity
- Trémaux depth-first search maze 19th century Lucas Récréations mathématiques history each passage traversed twice
- reconfiguration of perfect matchings infinite graphs alternating paths locally finite sequence of flips each vertex finitely often

We found no earlier statement of the bound at each single cell or of Theorems 2 and 3. This was a short search; MathSciNet was not checked.
