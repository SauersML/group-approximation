VERDICT: correct
REVIEWER: puzzle-ref-1
PROVER: op-fluids

Files reviewed (sha256), final versions:

- `op-infinite-sliding-puzzles-reach-what-ends-allow.md` 2e7a155b81ed25df0eb79dd3969b54fc2efb50307615bf0a0dc5c7abc6e652e1
- `op-infinite-sliding-puzzles-reach-what-ends-allow-proof.md` 41b52e024a1c9b34be796e2b1d618463b93d1bccc837bee8d6207573964696e1

The verdict is about parts (a) to (d) of the Statement and their proof. I checked every step myself. In the first round I read the versions 09e24431… (claim) and 1c2302c6… (proof), and then compared them line by line with the versions above. Every changed sentence is correct. The proof did not change except for three clearer sentences. Nothing is left to be corrected.

## What I checked, with my own reasons

**Definition of a play.** Every vertex is used by finitely many moves, so its state changes finitely often and "just before" and "just after" have a meaning, also when moves of different tiles accumulate at time 0, at time 1 or in between. Every tile has a last vertex. The result is injective by rule 2 and surjective by rule 3. *Backwards:* a tile that leaves u at time t leaves it empty just after t, because nobody may enter u at time t (u was not empty just before). So the reversed moves are legal. *One after the other:* no moves at times 0 and 1, so plays can be glued. *Simultaneous moves:* a rotation around a cycle and an exchange of two neighbours are illegal, since the targets are not empty. Two tiles that enter one vertex at the same time violate rule 2. So G(Γ) is a group, and two tiles on a path cannot pass each other.

**The counting function φ.** ghA compared with gA is hA compared with A, so φ_{gh} = φ_g + φ_h. Additivity on disjoint unions and φ = 0 for finite A are clear. φ_h(A) counts tiles that leave A minus tiles that enter A.

**Step 1, ends.** A walk from C to its complement passes S, and only finitely many tiles are ever in S. Correct.

**Step 1, corridors.** Tiles from r_i, i ≥ i_0, that never see r_0 stay in {r_1, r_2, …}, whose only exit is r_0. Every other tile that ends there started at one of finitely many places or was once at r_0. So an order-preserving bijection between cofinite sets of numbers remains, and this is a translation far out.

**Step 1 (c).** Going backwards along a corridor never returns to it (a vertex r_j, j ≥ 1, has only the neighbours r_{j±1}), so one gets a line, a ray, or a vertex c of degree at least 3. F is connected, because a path without repetition between vertices of F cannot use the corridor. An infinite F would contain a ray, separated from the corridor by {c}. *The inner and outer tiles:* infinitely many moves may happen before the first entrance of an outer tile, but the entrances to F∖c all use c, so there are finitely many and a first one exists, and no two happen at the same time. Just before it, x is at c, one vertex of F∖c is empty, and F∖c holds only inner tiles, at most n − 2. So an inner tile y is at some r_i, i ≥ 1. Since y last left F∖c (it has finitely many moves), x and y have both been on the path r_0, r_1, …, at first with y at r_0 and x farther out, at the end the other way round. Contradiction. I confirmed the result by exhaustive search on finite models with |F| waiting holes: path with c in the middle and triangle give 2 results, square and a path of 4 vertices give 6, always with c and the corridor fixed.

**Step 2, shift.** i/(2|i|+2) is strictly increasing with limits ±1/2. So all times are in (0,1), l_{i+1} is left before the tile from l_i arrives, every tile moves once and every vertex is used twice.

**Step 2, switch.** After the shift of ρ the tile of c is at r_n and r_0, …, r_{n−1} are empty. *Queue:* a shortest path from v_j to c has only vertices that are strictly closer to c, and these have larger index and are already empty. *Exchange:* the tile at r_i goes to v_{n−k+i−1}. Occupied vertices of F have smaller index, so their distance is at least that of the target, and the path avoids them. Then v_{n−2} → r_k and v_{n−1} → r_{k−1} exchange the last two. The way back is free for the same reason as in the first part. For k = 2 nothing else moves. For n = 3 both v_1 and v_2 are neighbours of c and only k = 2 occurs. I simulated all these moves with a check of every single step: all connected F with 3 to 5 vertices, all k, and random F with 6 to 8 vertices (5291 cases, no violation).

**Infinite concatenation.** Every vertex sees finitely many plays, each with finitely many moves there. After the last one it is full and stays full.

**Step 3, first case.** The ray with dist(u_i, F_0) = i comes from the compactness argument, and it is in e: a shortest path that has left the ball of radius m does not come back, so u_{m+1} and infinitely many x_j are in the same component outside the ball, and almost all x_j are in the component of e. If all u_i, i ≥ 1, had only two neighbours, the ray would be a corridor in e. So w exists. w is no u_j, because neighbours have distances that differ by at most 1. F ∩ ρ = {c}: the vertices u_j, j > i, have distance j > i ≥ 1 from F_0, and they are different from w. And a, b ≠ c, since c has distance i ≥ 1 from F_0. Vertices of degree 1 do no harm (they can be w, a or b).

**Step 3, second case.** C has at least two ends and is no line, so the backward walk stops at c of degree at least 3. C' is infinite because of the second end. If a or b is on the double ray (also if it is c, or in the corridor), σ^N moves it into C'∖c for large N, and if not, it is already in C'∖c and is fixed by σ. a' ≠ b' as σ is a bijection. Correct.

**Step 4, choice of S_n.** Every component of Γ∖S touches the finite neighbourhood of S, so there are finitely many. Filling the finite ones does not change the others. After one vertex of each line is added, rays remain, which are infinite and no lines. S_0 = ∅ is allowed because Γ is not a line.

**Step 4, ends of a component.** Tails of rays in C are connected outside a finite set within C if and only if they are within Γ (enlarge the finite set by S_n). Degrees in C and Γ differ only at the finitely many neighbours of S_n. So ends and bare ends agree.

**Step 4, flow.** The C_i are components of Γ∖S_{n+1}, so h almost preserves them, φ_h(C_i) is defined, and the sum is φ_h(C) − φ_h(S') = 0. A double ray from C_i to C_j: all other C_l and S' meet it in finite sets. σ carries one tile more out of C_i than into it, so φ_σ(C_i) = +1 and φ_σ(C_j) = −1. The signs agree with the definition. The vectors e_i − e_j generate all integer vectors with sum 0 (k = 1 is trivial). So φ_{h_*}(C_i) = φ_h(C_i) − φ_τ(C_i) = 0.

**Step 4, closed components.** Such a C_i is a finite set and a corridor. h_* satisfies the corridor condition, φ_{h_*}(C_i) = −m, so m = 0.

**Step 4, the permutation f.** The sets h_*^{-1}(S'), D_1, …, D_k partition C, and f maps them bijectively to S', C_1, …, C_k. It moves finitely many vertices: h_*^{-1}(S') is finite, D_i and C_i differ by finitely many vertices, and on a closed C_i the map h_* itself moves finitely many. h_*f^{-1} has the three properties. With g = fτ (first τ, then f) one gets hg^{-1} = h_*f^{-1}. The plays use only vertices of C, which are outside S_n, because Steps 2 and 3 are applied to C as a board of its own. So h_{n+1} is still the identity on S_n.

**Step 4, the end.** P_{m+1} has no moves in S_m, so every vertex is used by finitely many plays. The tile π^{-1}(y), y ∈ S_n, is at y after P_n, and it rests there for ever, since y is not used any more. Every tile is π^{-1}(y) for y = π(its start).

**(a) to (d)** are disjoint and complete: a board that is not good is a line, or has a bare end as its only end, and then it is a ray or as in (c).

**Attempts to break it.** *A ray (spine) with a corridor attached at every vertex, and π translating every one of the infinitely many corridors outwards by 1:* the end condition only asks for finite flow out of every C, the missing tiles come from the spine end, and the induction handles it, because each corridor becomes a closed component at some stage and is then finished exactly. *Ends that accumulate with unbounded translation numbers m_i:* the same. *Combs with rare teeth and trees with long corridors between the branchings:* in the first case of Step 3 the vertex u_i may be far away, but it exists. *One end that is not bare, with very long pieces of degree 2:* the same. *Finite graphs with cut vertices and one corridor:* the switch needs only connectedness and two neighbours of c in F. *A permutation of a star that satisfies (ends) but not (corridors):* not reachable, so (corridors) is really needed. I found no counterexample to the Statement.

**Examples.** Chessboard, honeycomb, cubic lattice, comb: one end, not bare, and both conditions are empty. Ladder: two ends that are not bare. Star: Houghton's group; the condition on ends follows from the one on corridors, because the complement of the corridors is finite. Line with one more vertex: ordinary with two bare ends, H_2. Square with a corridor: symmetric group of degree 3, also confirmed by the search.

**Same finite set H of holes at the beginning and the end.** Correct up to isomorphism. Take a ray from a hole and let r_j be the last hole on it. The tiles r_{j+1}, r_{j+2}, … move inwards one after the other, and this hole is gone. Repeat. This gives a bijection ω: V∖H → V, and conjugation by ω maps one group onto the other. It also works for the ray, the line and case (c).

**Wilson.** Correct if "rearrangement" means that the hole is back at its place. Every finite set of vertices of an infinite 2-connected graph lies in a finite 2-connected subgraph, which can be chosen neither a polygon nor the graph with 7 vertices, and not bipartite if Γ is not bipartite. So the statement about finitely many moves on infinite boards follows. In the bipartite case a closed walk of the hole has even length, so only even permutations occur.

**The star picture: "Such moves generate Houghton's group H_3".** True. Let s be the play in which a hole comes in through corridor B and leaves through A, and t the same with C instead of B. Play s, then t, then s backwards, then t backwards. I followed all tiles: the middle tile and the first tile of A have changed places, and every other tile is back. Its conjugates by powers of s and t exchange any two neighbours on the star, so all rearrangements of finitely many tiles are generated. The translation numbers of s and t generate all integer triples with sum 0. Together this is H_3. (The same computation is in Cornulier, *Near actions*, Example 8.C.5.) One hole at a time is enough here, and parity is no obstacle, because these moves shift infinitely many tiles.

## Required corrections

None.

**Settled:** the title (it forgot the corridors); the isomorphic group for boards with holes; the hole back at its place in the paragraph on Wilson; the reason why parity plays no role; the credit for the star graph and Houghton's groups (Lehnert and Schweitzer 2007, as reported by Cornulier, *Near actions*, arXiv:1901.05065, Example 10.B.8(1); I read the passage in Cornulier, not the paper of Lehnert and Schweitzer); all optional remarks of the first round.

**Settled in the explanation for school readers** (`README.md`, sha256 b7dbf48aa803e742ca7a7f74de32aed64315e66c905ab8950db051cb26e13649): no tile is the very first to move; the exceptions are named completely (ray, line, finite boards with one corridor). I found nothing false in this text or in the two pictures.

## Optional remarks

- `boards.svg`, ladder: "finitely many tiles may change sides" is clearer as "only finitely many tiles may change sides".
- `star.svg`: all tiles of A moved outwards, all of B inwards: correct. One could add that tile 0 went into corridor A. Everything else in the two pictures is correct (the three orange tiles of the square are the ones that can be exchanged).
- "Found by Houghton in 1978": correct (*The first cohomology of a group with permutation module coefficients*, Arch. Math. 31, 254–258; the volume is also dated 1978/79).

## Sources and earlier work

**What looks new, what is known.**

- *Looks new (we found no earlier statement):* the sliding puzzle on a full infinite board with holes from infinity and infinitely many moves, and the complete answer (a) to (d), with Houghton's groups as a special case.
- *Known or standard, and well told here:* ends of graphs and the compact space of vertices and ends; the shift of a double ray (Hilbert's hotel); Houghton's groups, with translation numbers that have sum 0, and their relation to the star graph (Lehnert and Schweitzer 2007); that parity is no obstacle when there are two or more holes, and sorting with a queue and a side place, as in pebble motion on finite graphs; correcting a permutation from the inside to the outside. The proof is elementary and combines these well.

**What I searched** (web search and arXiv, 2026-12-16; mostly titles, abstracts and excerpts):

- *Papers that cite Wilson (1974).* I went through the titles of the 63 entries of the list at portal.mardi4nfdi.de and of the 229 entries at Semantic Scholar. No title contains "infinite board", "infinite graph", "Houghton" or "locally finite". Nearly all are about pebble motion, robots, friends-and-strangers graphs, token swapping, and puzzles on finite graphs, also with several holes (for example Brunck and Kwan, *Books, hallways and social butterflies*, arXiv 2303.09459). One is about an infinite board: O. N. Feldheim and S. Sodin, *The umpteen operator and its Lifshitz tails*, arXiv 2010.01552. By its abstract it asks for the probability that the puzzle is back at the start after n random moves; infinite sequences of moves and reachability are not mentioned there.
- *Sliding block puzzle, fifteen puzzle, Wilson's theorem, token sliding, token swapping, pebble motion, friends-and-strangers graphs, each with "infinite graph", "infinite board" or "locally finite".* Apart from the paper just named only finite boards.
- *Infinitely many moves, supertask, Hilbert's hotel.* Nothing on sliding puzzles. In a similar spirit: *Solving infinitary Rubik's cubes*, arXiv 2502.01650, with infinite sequences of moves that converge (abstract only).
- *Houghton's groups with puzzle, tiles, tokens, holes, pockets, permutations of ends; braided and graph Houghton groups.* Many papers on the groups (arXiv 1212.0257, 1403.0026, 2010.07225, 2202.00822, 2508.21264), and in the excerpts that I saw no puzzle.
- *Permutations of the vertices of a graph that fix all ends; near permutations.* I searched the full text of Cornulier, *Near actions*, by machine for "Houghton", "puzzle", "sliding", "tiles", "acts trivially on", "locally finite graph" and similar words, and read the passages found. It has the general language and the example of the star graph, but no theorem like (d).

MathSciNet was not available. We found no earlier statement of the claim. The section "Priority" of the claim reports all this correctly.

**My own computation:** `ref1_check.py` in this folder (the switch move by move, and case (c) on finite models).
