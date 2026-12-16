VERDICT: correct
REVIEWER: puzzle-ref-2
PROVER: op-fluids

Files reviewed (sha256):

- claim `op-infinite-puzzle-groups-houghton-or-huge.md`: `769278d02a66c050a580ef52c4bddc273efc5fc3f2947653013128b4708483a7`
  (with exactly the two replacements R1 and R2 below: `a7c5e0493c548beffdbc657877e8fba98737b002cc0ea188a4e3fc6f44721b1c`; the verdict holds for that text too)
- proof `op-infinite-puzzle-groups-houghton-or-huge-proof.md`: `5f2f208166ec74fafecb0ef8c75d982d7020c2f6c649f22b09251c38fecbd04a`
- picture `alternative.svg`, looked at as an image.

Taken as given: the statement of `op-infinite-sliding-puzzles-reach-what-ends-allow` (definitions and parts (a)–(d)). Taken from the literature: Wilson's theorem and Brown's theorem. Everything else below I proved for myself. I did not read any other review of this page.

Both theorems are true, and the proofs prove them. My corrections to the earlier versions are all in, and I have compared the versions line by line and checked every changed sentence. Two small corrections are left, both in the new remarks on related groups. They do not touch the theorems or the proof.

# Part A. The mathematics

## Theorem 1, the two cases

**Complete and disjoint.** "All ends bare" and "at least one end not bare" are negations of each other. A board is infinite, connected and locally finite, so it contains a ray and has at least one end; so `n ≥ 1` in the tame case. Finite graphs without a corridor are not boards.

**Which part of the earlier theorem applies.**

- Ray: one end, bare. Part (a), trivial group, which is the symmetric group of degree 1. Consistent with "for `n = 1` a finite symmetric group".
- Line: two ends, both bare. Part (b), `Z`. Consistent.
- One end, bare, not a ray: part (c), symmetric group of degree `|F| − 1`. A lollipop, that is a corridor that ends in a loop, is of this kind.
- `n ≥ 2` and not a line: neither (a), (b) nor (c), so (d), which is stated for "all other boards".
- An end that is not bare: (a), (b), (c) are boards with bare ends only, so (d) again.

So the theorem is quoted correctly, and only its statement is used.

**Finitely many ends.** Let `r_0, r_1, …` be a corridor. For `i ≥ 1` the only neighbours of `r_i` are `r_{i−1}` and `r_{i+1}`. So `{r_1, r_2, …}` is a whole component of `Γ ∖ r_0`, and it has exactly one end. So a bare end is an isolated point of the space of ends. This space is compact for a connected locally finite graph. If all points are isolated, it is finite. In particular a bare end is never a limit of other ends.

**Identification with `H_n`.**

- Tails of corridors are corridors, and different ends are separated by a finite set, so `n` disjoint corridors can be chosen.
- Finitely many vertices outside: `V` together with the ends is compact, so an infinite set `X` of vertices outside would accumulate at an end. But a neighbourhood of that end is the tail of its own corridor, which does not meet `X`.
- Putting these vertices at the beginning of `ρ_1` only changes the numbering by a constant, so "translation far out" is not affected.
- Two corridors that belong to the same end have a common tail, so it is enough to test the corridor condition on `ρ_1, …, ρ_n`.
- The condition on ends follows: a component `C` of `Γ ∖ S` contains almost all or almost none of each `ρ_i`, and `π` maps almost all of `ρ_i` into `ρ_i`.
- So `G(Γ)` is the group of permutations of `n` disjoint rays that are translations far out on each ray. That is the definition of `H_n`, also for `n = 2`.

**Properties of `H_n`, own proofs.**

- *Sum 0.* Let `g` translate the ray `i` by `m_i` beyond the place `N`. Then `g` maps the complement of the `n` initial segments of length `N` onto the complement of the initial segments of length `N + m_i`. So the finite parts correspond and `nN = nN + Σ m_i`.
- *Onto, kernel.* Translations along a double ray formed by the rays 1 and `j` give `e_j − e_1`, and these generate the tuples with sum 0. The kernel consists of the permutations with finite support.
- *Countable, amenable, no free group.* Extension of the countable locally finite group `Sym_f` by `Z^{n−1}`.
- *`H_2`.* The conjugates of the transposition `(0 1)` by the powers of the translation are all `(k k+1)`; they generate `Sym_f`.
- *`H_n`.* The copies of `H_2` on the rays 1 and `j` contain the finitary symmetric groups of `ρ_1 ∪ ρ_j`. These sets have `ρ_1` in common, so together they give `Sym_f` of the union. And they map onto the tuples with sum 0.

**Brown.** `H_n` is of type `FP_{n−1}` and not `FP_n`, and it is finitely presented for `n ≥ 3`. `H_2` is not `FP_2`, so it is not finitely presented; `H_1 = Sym_f` is not finitely generated. So "finitely presented if and only if `n ≥ 3`" is right. The page never claims that boards with `n = 1` give `H_1`, which is good, because they do not.

## Theorem 1, the wild case

- *The sets `A_k`.* `V` is countable. Take finite sets `S_1 ⊂ S_2 ⊂ …` with union `V`. The component of `Γ ∖ S_k` that belongs to `e` is infinite, so it contains `k` vertices that have not been used. Every finite `S` lies in some `S_j`, so almost all `A_k` lie in the component of `Γ ∖ S` that belongs to `e`.
- *Ends condition.* As in the text. If `A_k` lies completely in `C` or completely outside, `π` moves no tile of `A_k` across. Only finitely many finite sets `A_k` remain.
- *Corridor condition.* A corridor belongs to a bare end, so to an end `e' ≠ e`. Take a finite `S` that separates the two ends. A tail of the corridor is not in the component of `e`, so it meets only finitely many `A_k`, and these are finite. So `m = 0` works.
- *Free group.* The free group of rank 2 is countable and residually finite, so it embeds in a countable product of finite groups `Q_i`, one for every element that is not trivial. By Cayley, `Q_i` embeds in the symmetric group of every degree `k ≥ |Q_i|`, so different degrees can be chosen one after the other. The product over the chosen degrees is a subgroup of `P`.
- *Not amenable.* Subgroups of discrete amenable groups are amenable. The remark "as a group without topology" is needed, and it is there.
- *Uncountable, not finitely generated.* Clear.

## "What exactly is a corridor?"

I proved the following, to compare the words with the definition. *An end `e` is bare if and only if only finitely many vertices of degree at least 3 lie near it* (that is, for some finite `S` the component `C` of `Γ ∖ S` that belongs to `e` has none). If `e` is bare, take `S = {r_0}`. For the converse take `S` not empty. `C` is infinite and connected, all its vertices have degree at most 2 in `Γ`, and one of them has a neighbour in `S`. So `C` is a ray, and it is a corridor.

So the description in words is correct, and all the special cases come out right:

- Two squares wide (ladder): degree 3 everywhere, open.
- Side rooms only at 1, 10, 100, …: infinitely many vertices of degree 3 converge to the end, open.
- Finitely many extra neighbours: bare.
- Two corridors that meet infinitely often: infinitely many vertices of degree at least 3, open.
- A ray with a new corridor attached to every vertex: the limit end is not bare, so the board is wild, although infinitely many of its ends are bare.
- A corridor that ends in a loop: bare, one end, finite symmetric group.

The "simple reason" is a correct heuristic. Far out in a corridor the order of the tiles cannot change, because every vertex, also the entrance, is used only finitely often. The step "one can sort independently at infinitely many of them" is exactly the group `P`.

## Theorem 2

**Walks and the fundamental group.** The state after a walk is a product of transpositions along its edges, and going along an edge and back cancels. So closed walks act through the fundamental group, and `W(Γ, v_0)` is its image. This is correct for infinite graphs and also for vertices with infinitely many neighbours, because walks are finite. Nothing in the proof uses finite degrees or a countable `V`.

**Blocks.** If a path leaves `B` at `a` and comes back at `b ≠ a`, adding this piece to `B` gives a larger connected subgraph without cut vertex. This gives all four statements:

- *Two blocks share at most one vertex, and each edge lies in one block.* Standard.
- *`e_B` is unique, and `p_B` meets `B` only in `e_B`.* Two different entrances would be joined by a path outside `B`.
- *Every path without repetition from `v_0` to a vertex of `B` enters `B` at `e_B`.* Same reason.
- *Partition.* Let `u ≠ v_0` and let `B` contain the last edge `xu` of a path. The path enters `B` at `e_B`, and it has visited `x ∈ B` before `u`, so `u ≠ e_B`. Conversely, if `u ∈ B ∖ e_B`, every path from `v_0` to `u` enters `B` at `e_B`, cannot leave and come back, and blocks are induced subgraphs, so its last edge is in `B`.

**Generators.** Blocks have no edge in common, so `T` meets each block exactly in the tree chosen there. `T` is connected, because every edge of `Γ` can be replaced by a path in the tree of its block. It has no cycle, because a cycle lies in one block. The path `p_B` in `T` ends at `e_B`, and it enters `B` at `e_B`, so it meets `B` only there. Now let `f = ab` be an edge of `B` outside `T`. The path in `T` from `v_0` to `a` enters `B` at `e_B`. Its first part is the path in `T` from `v_0` to `e_B`, which is unique, so it is `p_B`. After that it cannot leave `B`, because it could not come back to `a`, and its edges lie in `B` because blocks are induced subgraphs. The same holds for `b`. So the generator that belongs to `f` is `p_B w p_B^{−1}` with a closed walk `w` in `B`. These generators are enough for the fundamental group, and conversely each `p_B w p_B^{−1}` is a closed walk from `v_0`. So `W(Γ, v_0)` is generated by the images of all of them. No induction is needed, and nowhere is it used that `p_B` is a shortest path.

**Result of `p_B w p_B^{−1}`.** The tiles on `B ∖ e_B` do not move while the hole goes along `p_B`, because `p_B` meets `B` only in `e_B`. `w` touches only `B`. The way back undoes the way there. So `W(Γ, v_0)` is generated by the groups `W(B, e_B)`, which act on disjoint sets. That is a direct sum.

**One block.** Single edge: trivial. Polygon with `n ≥ 3` vertices: the fundamental group is `Z`, and one round is a cycle of length `n − 1`. All other finite blocks: Wilson. The exception is the graph with 7 vertices in which two vertices are joined by three paths with 1, 2 and 2 inner vertices.

**Infinite blocks.** Bipartite: closed walks have even length, so an even number of transpositions, and finite support. For the converse, the fan version of Menger's theorem for two paths holds in infinite graphs. The two paths together are an ear. Its two ends had degree at least 2 in `B''`, so they get degree at least 3. An odd cycle at the start stays in `B'`. The text now says that at least one step is made, so `B'` is not a polygon. `W(B', e_B)` is contained in `W(B, e_B)`, and Wilson's theorem applies to `B'`: finite, 2-connected, more than 7 vertices, not a polygon.

**Properties.** Directed unions of finite groups are amenable. A finitely generated locally finite group is finite. `W(B, e_B)` is trivial only for a single edge: 2-connected bipartite with 4 vertices is only the square, so all other bipartite cases have at least 5 vertices and contain the alternating group of degree 4; a graph that is not bipartite and not a polygon has at least 4 vertices and gives at least the symmetric group of degree 3. An infinite block gives an infinite group. So the criterion for "finite" and "finitely generated" is right.

**Computation (own code, plain simulation of the hole).** For all 771 connected labelled graphs with 2 to 5 vertices (521 of them with cut vertices), and for about 36 000 random connected graphs with 6 vertices (about 20 000 with cut vertices), I computed the group and compared it with the direct sum in Theorem 2. Order, partition and unique `e_B` were always as stated. All graphs that consist of two vertices joined by three paths, up to 7 vertices, agree with Wilson's list; the exception has order 120. Two squares with one corner in common give order 9.

## Examples, plain words, picture

- *Star of three corridors.* `s` and `t` generate `H_3`. My own calculation: if the middle is counted as the first place of the first corridor, `s` and `t` are the two standard translations, and their commutator is a transposition. Its conjugates connect all points, so they give `Sym_f`, and the images of `s` and `t` generate the tuples with sum 0. With one hole and finitely many moves nothing happens, because a tree has only single edges as blocks.
- *Ladder.* No corridors; the condition on ends is that only finitely many tiles change sides. Right.
- *Chessboard.* One end, no corridor, group of all permutations. One hole: all finitary even permutations of `V ∖ v_0`. Right.
- *Chain of rings.* Two ends, cut vertices of degree 4 arbitrarily far out, so wild; one hole gives a direct sum of cyclic groups of order 3. Right.
- *Title and plain words.* Correct. The three explanations in brackets are right as rough explanations.
- *Criterion "In short: a way to infinity is open if and only if …".* Correct for every ray that belongs to the end, with the words "on it": a vertex of a ray, except the first, has degree at least 2, so if only finitely many vertices of a ray have degree at least 3, a tail of the ray is a corridor. Conversely, a ray that belongs to a bare end runs in the corridor from some vertex on, so only finitely many of its vertices have degree at least 3. The earlier words "or beside it", which came from my own remark, could be misunderstood (a corridor may run beside an open field without a door), and they are gone.
- *Picture (new version).* Correct. The field no longer touches the upper corridor, and nothing sticks out over the frame.

## The remarks on related groups

- *`G(Γ) = Sym_ends(X_n)` if there are `n` ends, `n` finite, and none is bare.* True. Part (d) holds, and there are no corridors. A finite set `S` separates the `n` ends, and only finitely many vertices lie in `S` or in finite components of `Γ ∖ S`. So `V` splits into `n` infinite countable sets `V_i`, one for each end. If `C` is a component of `Γ ∖ S'` for any finite `S'`, it contains almost all or almost none of each `V_i`, because otherwise infinitely many vertices of `V_i` outside `C` would accumulate at the end of `V_i`, which belongs to `C`. So the condition on ends says exactly that each `V_i` differs from `π(V_i)` by finitely many vertices.
- *Finitely generated groups between `H_n` and `Sym_ends(X_n)` that are not amenable, `n ≥ 2`.* True. Take a finitely generated shift-similar group `G` that contains a free group of rank 2 (Theorem 3.28 there). Then `H_n(G)` is finitely generated (Corollary 5.11) and not amenable (Theorem 5.9). It contains `H_n`, which one gets with trivial elements of `G`, and it fixes the ends.
- *No board has such a group.* True, also up to isomorphism: tame groups are amenable, and wild groups are not finitely generated.
- *The sentence on Kornhauser's thesis.* True as it stands. See Part B, item 1.
- *"Both readers searched independently".* True for me. I have not read the other review.

# Corrections still open

**R1. Claim, "What is new and what is only well told", first new paragraph.** "The largest groups in Theorem 1 have a name" says too much. The groups of boards with infinitely many ends are not covered, and "largest" is not explained. Replace

> The largest groups in Theorem 1 have a name. If `Γ` has `n` ends and none of them is bare,

by

> Some of the wild groups have a name. If `Γ` has finitely many ends, say `n`, and none of them is bare,

**R2. Claim, same section, second new paragraph.** The sentence can be read as if all Houghton-like groups were not amenable. But `H_n` itself is one of them, with trivial `G`. Replace

> finitely generated groups that are not amenable: the Houghton-like groups of B. Mallery

by

> finitely generated groups that are not amenable, for example some of the Houghton-like groups of B. Mallery

# Part B. Sources

Searched on 2026-12-16 on the web and arXiv: sliding puzzles on infinite graphs, with Houghton's groups and with ends; puzzle groups of separable graphs, blocks, pebble motion, friends-and-strangers graphs; permutation groups that fix the ends of a graph; quasi-automorphisms and near actions; mapping class groups of infinite graphs; the infinite fifteen puzzle. I read the passages named here in the papers themselves, except where I say otherwise. Wilson's own paper was not accessible (publisher page refused), so I compared his theorem with the way it is quoted in the works in items 1 and 2. Brown's paper I did not read; his theorem is quoted in many later papers, for example S. R. Lee, *Geometry of Houghton's groups*, arXiv:1212.0257 (seen in search excerpts only). MathSciNet was not checked.

**1. Finite graphs with cut vertices: known.** D. M. Kornhauser, *Coordinating pebble motion on graphs, the diameter of permutation groups, and applications*, Master's thesis, MIT/LCS/TR-320, 1984, Section 3.3. Page 30: for one blank the subpuzzle graphs are the nontrivial maximal biconnected components, which are the blocks that are not single edges. Theorem 3 on page 34, steps 5b and 6b: the puzzle is solvable if and only if all subpuzzles are solvable and the pebbles outside them are at their old places, and for one blank Wilson's criterion decides each of them. Proof of 5b on page 36: solve one subpuzzle after the other, bring the blank there and go the same way back. This is the direct product decomposition of Theorem 2 for finite graphs, in the language of solvability. How I read the thesis: the scan has no searchable text, so I looked at the page images of the title page and of pages 2–4, 13–15 and 28–36. For one blank the thesis is brief: the details on page 31 are for two or more blanks, and step 6b on page 35 says that it is "easy to show" that the parts are then the nontrivial biconnected components. The statement is there, and the proof of 5b covers any number of blanks. The conference version, D. Kornhauser, G. Miller, P. Spirakis, FOCS 1984, 241–250, states it for groups and for any number of holes. Section 2.1 on page 243: the group of rearrangements "is the direct product of its actions on the orbits", and "the proof will be in the final version". For one hole the orbits lie in the sets `B ∖ e_B`, so the finite case of the direct sum is a special case, as the page says.

**2. The same, newer.** F. Brunck and M. Kwan, *Books, hallways and social butterflies*, arXiv:2303.09459, Section 5, give an algorithm that tests a puzzle part by part, for one empty vertex with Wilson's conditions in each part; for one empty vertex the parts are the blocks. Their Corollary 6.1 counts the components of the state space block by block, which for one empty vertex is the index of the direct sum in Theorem 2 in the symmetric group of degree `n − 1`, where `n` is the number of all vertices. (In the text that I read the factor for a polygon does not look right for one empty vertex; it should be `(n − 2)!`, as in Defant and Kravitz. Do not copy it.) C. Defant and N. Kravitz, *Friends and strangers walking on graphs*, arXiv:2009.05040, Theorem 2.5 (Wilson's theorem) and Proposition 2.6 (many components if there are cut vertices), say that this is why Wilson restricted himself to graphs without cut vertices. J. van den Heuvel, *The complexity of change*, arXiv:1312.2816, Theorem 4.1 and the text after it, says that tokens cannot cross a cut vertex. In the passages I read, none of these three writes the group as a direct sum over the blocks.

**3. Infinite graphs, one hole, finitely many moves.** I found no statement of Theorem 2 for infinite graphs. O. N. Feldheim and S. Sodin, arXiv:2010.01552, study a random walk of this puzzle on infinite graphs and cite Wilson; a search of their text for "alternating" and "amenable" finds nothing about the group of reachable permutations. For an infinite 2-connected board the result is an immediate consequence of Wilson's theorem, and the page says so.

**4. The groups in Theorem 1.** For a board with `n` ends that are all not bare, `G(Γ)` is a group that has a name: `Sym_ends(X_n)`, the permutations `g` of `n` copies of the natural numbers for which every ray `R` differs from `g(R)` by finitely many points. See E. Bashwinger and P. DeBonis, *Property Gamma and McDuff factors from shift-similar and Houghton-like groups*, arXiv:2611.09227, Sections 3.1 and 3.2, who also note that `H_n` is a subgroup. They study its countable subgroups. I found no statement there on the full group being amenable, uncountable or containing free groups, but for `Sym_ends(X_n)` this is obvious, because it contains the full symmetric group of a ray. The page now cites this paper. Groups between `H_n` and `Sym_ends(X_n)` that are finitely generated and not amenable exist: the Houghton-like groups `H_n(G)` of B. Mallery and M. C. B. Zaremsky, arXiv:2202.00822, for `n ≥ 2` and a finitely generated shift-similar group `G` that contains a free group (Theorem 3.28, Theorem 5.9, Corollary 5.11). This does not contradict "there is nothing in between", because those groups do not come from boards. The page now says so.

**5. The alternative itself.** I found no earlier statement that for the groups of permutations that fix the ends of a graph, or for sliding puzzles, there are only two cases, finitely generated and amenable or uncountable with free subgroups. The proof is short once parts (a)–(d) are known, and the page says this honestly. The right wording is "we found no earlier statement", and "new, as far as we know" is acceptable next to it.

# What I could not settle

- Whether Wilson's paper itself contains a remark on graphs with cut vertices or on infinite graphs. I could not open it.

This does not touch the mathematics.
