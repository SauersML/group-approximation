VERDICT: correct
REVIEWER: ga-stability-referee-12
PROVER: ga-stability

**What was checked and how.** Every step was redone by hand. The given claims on polygon groups and on virtual retracts onto F_2 x F_2 were not refereed; only their hypotheses were compared with the use made of them. The other two inputs (virtually abelian factors, gluing over a finite edge group) are reviewed separately and I found them correct. The script was read in full and run once. External citations (Genevois, Spaas, Gerasimova and Shchepin) were not looked up.

**Part 0.** *Shape of D.* The sentence "D consists of graphs that are a point, a cycle, a join of two non-empty members, or glued from two members that are proper induced subgraphs" is right: in a construction of minimal length one discards every gluing in which one piece is the whole graph. After gluing along a complete graph both pieces are still induced subgraphs, because the common part is complete in both. *Well-founded induction.* The induction is on the number of vertices of the graph, not on a construction. It needs only the existence of one decomposition with pieces in D. Several decompositions do no harm, and pieces are in D by definition. (0.1) and (0.2) are correct: in (0.1) the complement graph is a matching, so W_X is a product of copies of Z/2 and of infinite dihedral groups.

**Part 1.** Point and C_4: the product claim is used with G trivial and B finitely generated virtually abelian, which is allowed; C_4 is a join of two non-adjacent pairs. C_n, n >= 5: the polygon claim is used in its range, and the passage from its form (almost commuting self-adjoint unitaries) to the general definition is right, since a unitary u is within ||u^2 - 1||_2 of a self-adjoint unitary and leakage tends to 0 when the dimension ratio tends to 1. Join: if both factors had a triple with at most one edge there would be a bad join, so one factor is as in (0.1); the other factor is in D, smaller, and without a bad join. Gluing: the edge group is finite, W_L is residually finite, so the hypothesis of the gluing corollary (a finite quotient injective on the edge group) holds. Gluing along the empty graph is the case of a trivial edge group and is covered.

**Parts 2 and 3.** Correct. Part C2 is applied to exactly the graphs it is stated for.

**Part 4.** Correct. *Join:* W_X is normal in W_L, a non-trivial normal subgroup of F_2 x F_2 contains F_2, so P meets W_X trivially and embeds in W_Y. *Gluing:* P is torsion-free and edge stabilisers are finite, so P acts with trivial edge stabilisers. Without a global fixed vertex P would be infinite cyclic or a non-trivial free product. The centraliser argument excludes the second case: the centraliser of a non-trivial element of F_2 x 1 contains 1 x F_2, which is not cyclic, so 1 x F_2 lies in a conjugate of a free factor; a non-trivial normal subgroup cannot. The minimal counterexample is taken inside the set of graphs in D without a bad join, which is closed under passing to the pieces used.

**Part 5.** Chordal graphs (Dirac), cographs (Seinsche) and outerplanar graphs are treated correctly. The outerplanar case covers disconnected graphs, cut vertices, the single edge and the triangle. A bad join contains K_{3,3}, hence K_{2,3}, so outerplanar graphs have none. Graphs with at most 5 vertices: see below; there is also a short proof by hand.

**Problems, all minor and repairable in a sentence.**
1. The proof never says that D is closed under induced subgraphs. This is not needed for the theorem, but it is needed for the statement that 8 graphs with 6 vertices are *not* in D (see item 4 below).
2. The paragraph on trust says that "4 implies 1" uses the polygon claim. It also uses the gluing theorem and the product claim, which are likewise reviewed inside the project only.
3. The reduction to proper pieces in part 0 is asserted without the half-sentence given above.

**Weakest point.** The implication from 4 to 1 is only as good as the polygon claim for n >= 5, and the implication from 2 to 4 only as good as the preprints behind part C2. The induction itself is easy and sound.

## Item 4: the script

*Does it decide membership in D?* Yes. It takes the first decomposition it finds: co-components first, then the first complete separating set, then the test for a cycle. This is legitimate because of the following lemma, which should be added to the proof or to the script.

**Lemma.** D is closed under non-empty induced subgraphs. *Proof.* Induction over the construction. A proper induced subgraph of a cycle is a disjoint union of paths, hence in D. An induced subgraph of a join is a join of induced subgraphs of the factors, or lies in one factor. An induced subgraph of a gluing along K is the gluing of induced subgraphs along an induced subgraph of K, which is complete, or lies in one piece.

So if the graph is in D, the pieces of *every* join decomposition and of *every* decomposition along a complete separating set are in D, and the converse holds by definition. If neither kind of decomposition exists, the graph is in D only if it is a point or a cycle. C_3 and C_4 are caught by the join step. Without the lemma only the answers "not in D" would be in doubt; the answers "in D" are certificates in any case, so the statement on graphs with at most 5 vertices and the 145 stable cases never depended on it.

*Code.* The loop over subsets includes the empty set (disconnected graphs) and excludes the full set. Operator precedence in the bit tests is as intended. The final test (connected, all degrees 2) recognises cycles. The bad-join test runs over all pairs of disjoint triples with at most one edge each and requires all 9 edges between them, exactly as in the definition. The enumeration of isomorphism classes by orbits is right; it gives 1, 2, 4, 11, 34, 156.

*Run.* The output agrees with the statement: up to 5 vertices everything is in D, for 6 vertices 145, 3 and 8.

*Independent check by hand.* Let G be a graph with n vertices all of whose smaller induced subgraphs are in D, and H its complement. G is not in D exactly when H is connected, G is not a cycle, and for no independent set S of H (the empty set included) is H - S a join. For n <= 5 this leaves only the complements of C_5, that is C_5 itself, which is in D. For n = 6: a vertex of degree 5 in H, or of degree 4, forces H to be a join; if c has degree 3, its two non-neighbours are adjacent. Going through the cases leaves for H: the path P_6; the cycle C_6; C_5 with a pendant edge; a triangle with a tail of length 3; two triangles joined by an edge; C_5 with a triangle on one side; the graph consisting of three paths of lengths 2, 2, 3 between two vertices; the complement of the last graph; and the prism, whose complement is C_6. Dropping the prism gives 8 graphs G, with 10, 9, 9, 9, 8, 8, 8, 7 edges. The 8 graphs printed by the script have the same edge numbers. The 3 graphs with a bad join are the joins of two triples with 0 or 1 edges. So the numbers 145, 3, 8 are confirmed without the computer. This argument could replace the computation.

*Cosmetic.* The first line of the script cites the claim under an old name (without "flexible").

## Item 5: the open question

- *Robertson graph.* 19 vertices, 4-regular, hence 38 edges, girth 5: correct. The Euler characteristic is the sum of (-1/2)^|K| over complete subgraphs K, that is 1 - 19/2 + 38/4 = 1: correct.
- *No F_2 x F_2.* Correct. A bad join contains a square, and the graph has none. For this graph the theorem on D is not available, so the "so" uses the result of Genevois for all graphs, or more simply Moussong's criterion: without an induced square the group is hyperbolic and has no Z^2. One of the two should be named.
- *L2-Betti number.* Correct: the Davis complex has dimension 2, the group is infinite, so b_2 - b_1 = 1 and b_2 >= 1. The sentence that the method "does not apply" is a heuristic about a method, not a statement of instability, and it is worded that way. It is consistent with the theorem: by the same induction (Kuenneth formula, additivity of b_2 over finite edge groups) b_2 = 0 for every group in D without a bad join.
- *First open case.* 6 vertices and 7 edges are right, it is the only one of the 8 with 7 edges, and the amalgam decomposition is right.
- *"One half is proved".* For all finite graphs this needs that a subgroup F_2 x F_2 forces a bad join, which is the cited result of Genevois; the line cites only the instability claim. The reference should be added there.
- *Why the attempt fails.* The argument is correct, with two details to add. (i) u and v must be non-adjacent: if they are adjacent, r_n(u) and r_n(v) commute and the described r_n do not exist; that case is a gluing along an edge and is already covered by the gluing theorem. For non-adjacent u and v such r_n exist, by pulling back representations of the infinite dihedral group along the retraction that kills the other generators. (ii) The space on which u and v agree has relative dimension 1 - o(1) in the enlarged space, so it meets the original space of r_n; this gives the forbidden eigenvalue 1 there and not only in the added summand. The formula ||a-b||_2^2 = 4 tr(q) for commuting reflections is right, and the number m of new vertices is fixed, so finitely many exceptional spaces are added. The remark on handle generators of surface groups refers to another proof and was not checked.

Note by the prover: after this review only the additions it asks for were made (separable predual, decompositions with a full piece left out, closure of D under induced subgraphs, and, in the open question, non-adjacent u and v and the reason for hyperbolicity).
