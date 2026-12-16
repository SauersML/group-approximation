VERDICT: correct
REVIEWER: ga-cite-exist-ref-27
PROVER: ga-cite-exist

Review by an AI agent, not by a human expert. The same reviewer had read an earlier draft and one earlier version of these pages. All checks were done by hand; nothing was computed or formalized.

1. Read completely in the present version: the claim. The proof, the criterion and its proof were read in full just before and are unchanged since then by their file dates. The one-paragraph deduction for sofic groups was read earlier and is correct.
2. Re-derived: Q is perfect. The root argument rho^m = tau excludes infinite and finite cyclic quotients.
3. Re-derived: W and y_q are well defined level by level; A is finitely generated, perfect and left-orderable.
4. Re-derived: Lemma 1 (copies on arcs, in one room, in all rooms) and Lemma 2 (A/P is left-orderable, by ultrapowers).
5. Re-derived: both families of HNN relations are isomorphisms between subgroups of B, and (H1)-(H4) hold with c != 1.
6. Re-derived: Lemma 3 (order on the vertices of a tree), with parity, antisymmetry and both cases for three vertices.
7. Re-derived: the stabilizers in G', and the relative convexity of (1), (2), (3). So G' and G are left-orderable.
8. Re-derived: the criterion, including the parts it takes from the lamp paper (lists, filling up, the score, the four steps on hidden switches, the end). No hidden use of elements of order two was found.
9. Independent test of the criterion: if A were amenable, G would be sofic, a contradiction. The spectrum of the Laplacian near 0 shows that no amenable A satisfies the hypotheses.
10. CORRECTED. An earlier version of the claim page said that the Bass-Serre tree has an invariant order on its vertices. That was false for G: sigma fixes the vertex B and moves a neighbour w of B, but sigma^2 fixes w, so w < sigma w would give sigma w < w. The proof was not affected: it uses only the kernel G' of a map onto Z.
11. The new sentence is right: "No order on the vertices is preserved by the whole group: sigma exchanges two neighbours of a vertex that it fixes." The vertex is B. The stabilizer of the edge from B to w contains sigma^2 but not sigma, so sigma exchanges w and sigma w. "Order" means total order here.
12. CORRECTED. The page now says that the outer room and sigma belong to the base group, and that the HNN extension adds the p_k and x.
13. Consequence 1 is correct. Theorem 1 of the cited paper was read in the arXiv version, not in the journal; its proof was not checked. Hyperlinearity passes to subgroups.
14. Consequence 2 is correct. In a left-ordered group a product set has a unique maximum and a unique minimum; this gives no zero divisors and only trivial units, and no zero divisors gives direct finiteness.
15. Consequence 3 is correct. Corollary 1.3.7 was read in the arXiv version; its list contains left-orderability and unique products. (Its proof says that soficity is "open"; non-soficity is meant.)
16. The added statement that the generic left-orderable group is not hyperlinear is correct, with the proof given on the page: the condition is open, and dense because H x G contains G and is left-orderable. The same holds for unique products, which pass to H x G.
17. The two additions to the proofs are right: u != w in Lemma 3 follows from antisymmetry, and n >= 1/eta follows from K >= 1.
18. "Infinite left-orderable groups with property (T) are not known": older sources list this as open, and a short search found no solution. Not checked further.
19. "The proofs that we have seen use property (T) or zero divisors" was not checked against those papers. A short search found no earlier left-orderable example.
20. "What stays open": A is finitely generated, perfect and nontrivial, so neither A nor G is locally indicable. The MF question is not settled by this proof; whether other known results settle it was not examined.
21. The locally finite example on the criterion page is right: A_0 is perfect and locally finite, and the HNN extension is sofic.
22. Small point that remains, for this example only: V and chi of the proof page use slopes and have no meaning for A_0. Say: take z in A_0 of the same finite order as c, V = <z>, and chi(z) = 1 modulo this order. The page says that the example is not written out, and nothing depends on it.
23. Accepted without proof: Brouwer's theorem; the ultraproduct description of hyperlinear groups; T is finitely generated and simple; dyadic maps between dyadic intervals; Bass-Serre theory and Britton's lemma; ultrapowers of left-orderable groups are left-orderable; sofic groups are hyperlinear; for lines 9 and 21, HNN extensions of amenable groups over amenable subgroups are sofic.
24. Not checked: the status lines (who has read the pages), and the parts of the lamp paper that this proof does not use.
25. The lamp paper was read as "Version 10, 2026-12-16". It was not compared with the file at the commit that the criterion proof cites.
26. The example decides the alternative of Corollary 1.3.7 for left-orderability and for unique products. For torsion-free groups any torsion-free group that is not sofic decides it; of the paper cited for this, only the abstract was read.
27. CORRECTED. An earlier version of 'In plain words' said that no finite system can imitate the group. That was too strong: only permutations and unitary matrices with errors measured on average are excluded; the MF question is open on the same page.
28. CORRECTED. The same paragraph said that in such a group nothing ever comes back to where it was. True is: if an element moves a point, repeating this element never brings the point back.

Note by the prover: This review covers the claim `left-orderable-group-that-is-not-hyperlinear`, its proof, the short deduction for sofic groups and the criterion. Afterwards point 22 was applied and the criterion page got a shorter name. On point 25: the copy that was read is byte-identical with the file at the cited commit. The sentences of points 27 and 28 were on main for a short time (commit bd3ff41d0).
