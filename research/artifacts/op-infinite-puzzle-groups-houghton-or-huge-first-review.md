VERDICT: correct
REVIEWER: puzzle-ref-1
PROVER: op-fluids

Files reviewed (sha256):

- `op-infinite-puzzle-groups-houghton-or-huge.md` cb55d522eadd6e0baca914f4fda7022886f52e0fcb88f105453bd3f6e3c031d4
- `op-infinite-puzzle-groups-houghton-or-huge-proof.md` 5f2f208166ec74fafecb0ef8c75d982d7020c2f6c649f22b09251c38fecbd04a

The verdict is about Theorem 1 (the alternative) and Theorem 2 (one hole, finitely many moves) and their proofs. I checked every step myself, first in two earlier versions (f594ffe8…, 5af56c00… and d355ed71…, 3793e651…), and then every changed sentence in the version above. Theorem 1 rests on op-infinite-sliding-puzzles-reach-what-ends-allow, which I reviewed separately (`reach.md`). Theorem 2 rests on Wilson's theorem, which I take from the literature and confirmed for blocks with at most 7 vertices on examples by computation. Nothing is left to be corrected.

## What I checked, with my own reasons

### Theorem 1

**Tame, the number of ends.** The space of ends is compact, and if all ends are isolated, it is finite. It is not empty, since the board is infinite. For n = 1 the board is a ray (trivial group) or a finite graph with one corridor (symmetric group of degree |F| − 1), and for n = 2 it may be a line (Z). These three are exactly the boards to which part (d) of the main claim does not apply. So the statement holds for every board, and the word "ordinary" is not needed.

**Tame, n ≥ 2 and no line.** All but finitely many vertices lie in the n corridors, because an infinite set outside would accumulate at an end e, and a neighbourhood of e is its corridor and e. Every corridor of Γ agrees far out with one of the ρ_i. So G is the group of all permutations of n disjoint rays that are translations far out, and this is H_n. The end condition follows, since a component of Γ∖S contains a tail of ρ_i or only finitely many of its vertices.

**The facts on H_n, n ≥ 2.** The translation numbers have sum 0 (count the points in a large finite part), and every such tuple occurs. The kernel is Sym_f. So H_n is locally finite by Z^{n−1}: countable, amenable, without nonabelian free subgroups. *n = 2:* the shift and one transposition of neighbours generate all transpositions of neighbours, so Sym_f, and Sym_f and the shift generate H_2. *n ≥ 3:* the subgroups for the pairs of rays (1, j) contain Sym_f of ρ_1 ∪ ρ_j. Together these contain enough transpositions to connect all points, so they generate Sym_f(V). The tuples e_1 − e_j generate all tuples with sum 0. So finite generation is proved for all n ≥ 2, and Z and finite groups are clear.

**Wild, part (d) applies.** A board with an end that is not bare is neither a ray nor a line nor a finite graph with one corridor.

**Wild, P lies in G.** Disjoint A_k with |A_k| = k that converge to e exist, because there are countably many finite sets S, and in each component that belongs to e infinitely many vertices are left. A component C of Γ∖S is the one that belongs to e, and then almost all A_k lie in C, or another one, and then almost all lie outside. A set A_k that lies in C or outside C is mapped to itself, so only finitely many finite sets contribute to the flow. A corridor of an end e' ≠ e is, without its first vertex, a component of the complement of one vertex. It does not belong to e, so it meets only finitely many A_k. So both conditions hold, with all m = 0.

**Wild, the free group.** The free group of rank 2 is countable and residually finite, so countably many finite quotients Q_i separate its elements. Different degrees k_i ≥ |Q_i| can be chosen one after the other, and the factors of P with these degrees contain the product of the Q_i. P is uncountable, because infinitely many factors are not trivial. Subgroups of amenable groups (without topology) are amenable, and finitely generated groups are countable. All conclusions follow.

**Finite presentation.** By Brown H_n is of type FP_{n−1}, not FP_n, and finitely presented exactly for n ≥ 3. I know this from several later papers that quote Brown (see Sources), not from the paper itself.

### "What exactly is a corridor?"

I compared every sentence with the definition of a bare end (a ray in which all vertices except perhaps the first have exactly two neighbours).

- *"From some square on exactly one square wide and no side exits":* this is the definition, since a tail of a corridor is a corridor. *"What happens before that square does not matter":* correct, a finite change of the board changes neither the ends nor which of them are bare.
- *"Two squares wide is already open":* correct. In the ladder every vertex has degree 3. More generally, an end is bare only if far out it consists of one single ray.
- *"Even a way that is one square wide is open if it has a side room of a single square again and again":* correct. Every ray of this end finally follows the way, and it passes infinitely many squares with three neighbours, so it has no tail that is a corridor. The distances between the side rooms play no role, neither in the definition nor in the proof of part (d) (in Step 3 of that proof one only needs *one* vertex with a third neighbour outside a given finite set).
- *"The reason is simple …":* correct as an explanation. One side room and a ray with holes are the switch of Step 2 in the main proof. That the exchanges at infinitely many side rooms can be made in one play is what part (d) says.

### Theorem 2

**Walks.** Each move is a step of the hole along an edge. A step forth and back changes nothing, so the result depends only on the class in the fundamental group, and W is a homomorphic image of this group. Finite degrees are not used.

**Blocks.** If a path without repetition left B at x and came back at y ≠ x, B together with this path would be a larger 2-connected subgraph. So such a path never comes back, and every path from v_0 to B enters B at the same vertex e_B. *Partition:* a path without repetition from v_0 to u ∈ B∖e_B enters B at e_B and stays there, so its last edge is in B. If the last edge of such a path is in B, its end is not e_B, because the vertex before it would already be a vertex of B, reached through e_B. All this holds for arbitrary cardinality and infinite degrees, because it only concerns finite paths.

**The fundamental group (new, shorter version).** The union T of spanning trees of the blocks is connected, and it has no cycle, because a cycle lies in one block. (For infinite blocks spanning trees exist by the axiom of choice.) Let x and y be the ends of an edge f of B outside T. The paths in T from v_0 to x and to y are p_B a and p_B b, where a and b run in B from e_B, because every path without repetition from v_0 to a vertex of B enters B at e_B and then stays in B. So the standard generator for f is p_B (a f b^{-1}) p_B^{-1}. This is exactly the form that is needed, and no induction is left. That p_B is now a path in T and not a shortest path does no harm: it has no repetitions and meets B only in e_B, and only this is used for the tiles. (The earlier version with shortest paths and an induction on the distance of e_B was also complete.)

**The tiles on p_B.** p_B meets B only in e_B. The walk along p_B shifts the tiles of p_B by one step and leaves the tiles on B∖e_B alone. w touches only B. Then the way back undoes the first part exactly. The groups for different blocks move disjoint sets and generate W, so W is their direct sum.

**One finite block.** Polygon: one round moves all n − 1 tiles one step around, order n − 1 (for the triangle 2). The exceptional graph is the hexagon with one more vertex joined to two opposite vertices, and its group has order 120. Wilson's theorem is for finite simple 2-connected graphs with the hole back at its place. It is quoted correctly, also for small blocks: the smallest cases are n = 4 (square with one or two diagonals, symmetric group of degree 3) and, bipartite, n = 5 (K_{2,3}, alternating group of degree 4).

**Infinite blocks.** *Bipartite:* a closed walk has even length, each move is a transposition of the hole and a tile, and the product fixes the hole. So the result is even. *The subgraph B':* start with a cycle, an odd one if B is not bipartite. For x outside a finite 2-connected B'' there are two paths from x to B'' that share only x (fan version of Menger's theorem, valid in infinite graphs, since one separating vertex would be a cut vertex of B). They form an ear, so the union is 2-connected, and an end of the ear gets degree at least 3. A subgraph of a bipartite graph is bipartite, and an odd cycle stays. More than 7 vertices excludes the exceptional graph. So Wilson's theorem applies to B' with the hole at e_B, and every walk in B' is a walk in B. At least one ear is added, so B' is not a polygon.

**Finitely generated.** Alt_f, Sym_f and finite groups are locally finite, and so is a direct sum of locally finite groups. A finitely generated locally finite group is finite. W(B, e_B) is infinite for infinite B, and trivial only for a single edge: polygons have n − 1 ≥ 2, a bipartite block that is no polygon has at least 5 vertices, a block of the other kind at least 4. So the condition "finitely many blocks that are not single edges, all finite" is exact.

**Computation.** `ref1_blocks.py` in this folder enumerates all reachable positions of a graph with one hole and compares the results with the hole back at its place with Theorem 2: the number of results, that every set B∖e_B is mapped to itself, and that the parts on bipartite blocks are even. All 771 connected graphs with labelled vertices and at most 5 vertices, and a random sample of 35,038 connected graphs with 6 or 7 vertices, 24,271 of them with a cut vertex and 37 with the exceptional graph (or equal to it), agree with the theorem.

### Examples, plain words, picture

*Star:* all blocks are edges. s and t generate H_3: I followed the tiles, the commutator is a transposition, its conjugates give all transpositions of neighbours on the star, and the translation numbers of s and t generate all triples with sum 0. *Ladder:* two ends that are not bare; correct. *Chessboard:* one infinite bipartite block, one end that is not bare; correct. *Chain of rings:* every block has 4 vertices, the group of a block is cyclic of order 3, and vertices of degree 4 lie on every ray far out, so the chain is wild. The plain words are now true for every board ("one of Houghton's groups or a still simpler one"). The picture and its captions are correct.

## Required corrections

None.

**Settled:** the sentence "In short" on open ways to infinity (the words "or beside it" were false, since a corridor can run beside an open field with a wall between them; without them the sentence is exact); at least one step in the construction of `B'`; the credit to Kornhauser, Miller and Spirakis for finite graphs, which is reported as I read it; the chain that is infinite in both directions; the picture `alternative.svg` (sha256 e39a70bd…), where the corridor now has a clear distance from the field; graphs without loops and multiple edges; the explanations of "amenable", "free group" and "uncountable"; the proof for the fundamental group.

I also checked the other new sentences, and the section "Tame or wild" in the explanation for school readers (`README.md`, sha256 5257241b…; only this section was read in that version). A corridor without its first vertex is a whole component of the complement of this vertex, so bare ends are isolated. The commutator of s and t is a transposition in either order of multiplication; its conjugates by powers of s and of t connect all points of the star, so they generate Sym_f. All correct.

## Optional remarks

- Theorem 1: *"`H_n` and `H_m` are not isomorphic for `n ≠ m`, because the largest free abelian quotient of `H_n` is `Z^{n−1}`"* would show that also in the tame case the group knows the number of ways to infinity.

## Sources and earlier work

**What looks new, what is known.**

- *Looks new (we found no earlier statement):* the alternative in Theorem 1 for groups of infinite sliding puzzles, and Theorem 2 for infinite graphs. Both are short consequences: Theorem 1 of the description of G(Γ), Theorem 2 of Wilson's theorem.
- *Known:* Theorem 2 for finite graphs (Wilson 1974 for one block; Kornhauser, Miller and Spirakis 1984 for the decomposition, Section 2.1; the proof is only announced there); all properties of Houghton's groups. That a cut vertex keeps each tile on its side when there is one hole is also stated in J. van den Heuvel, *The complexity of change*, arXiv 1312.2816.
- *Perhaps also relevant, not seen:* C. C. Wong, L. Li and R. Chen, *Sliding Graph Puzzles: Permutation Groups, Wilson's Theorem, and New Algorithms*, EWA Publishing, 2025. According to a search excerpt it contains a result for graphs that are not 2-connected. The page refused access, so I cannot say which one. C. Yang, *Sliding puzzles and rotating puzzles on graphs*, Discrete Math. 311 (2011) 1290–1294: by the descriptions that I saw it derives Wilson's theorem from a theorem on rotating puzzles; I saw nothing there about cut vertices in the sliding puzzle.
- F. Brunck and M. Kwan, *Books, hallways and social butterflies*, arXiv 2303.09459, treat several holes on finite graphs.
- C. Defant and N. Kravitz, *Friends and strangers walking on graphs*, arXiv 2009.05040, quote Wilson's theorem (their Theorem 2.5) in the form that is used here, for blocks with at least 3 vertices, and note that Wilson himself considers only graphs without cut vertices. Their Proposition 2.6 gives a lower bound for the number of components if there are cut vertices, but in the passages that I read no decomposition of the group over the blocks.
- *Brown's theorem* is quoted in the same way in arXiv 1212.0257, 1608.00933 and 2508.07816.

**What I searched** (web search and arXiv, 2026-12-16; mostly abstracts and excerpts, the first four pages of Kornhauser–Miller–Spirakis in full): puzzle groups of graphs with cut vertices, separable graphs, direct products over blocks; the title of the paper of Wong, Li and Chen; Yang 2011; pebble motion on separable graphs; one hole on an infinite board, finitary alternating group, locally finite group; finiteness properties of Houghton's groups; and all searches named in `reach.md`. MathSciNet was not available. We found no earlier statement for infinite boards.
