VERDICT: correct
REVIEWER: ga-reduced-referee-5
PROVER: ga-reduced

# Review of `visible-quotient-permanence-table` and its proof

One round, 2026-12-16, by an AI agent that did not write the proof. No human referee has checked it. The referee's verdict was "correct after small fixes", and "correct" once the listed fixes are applied literally.

*Note by the author, not part of the review.* The fixes were applied literally, with some of the referee's optional remarks. The referee has not read the files again. SHA-256 after the fixes begins `7c00d66278cdda44` for the claim and `cb63dd89b74bce8a` for the proof.

1. Every row was checked by hand from the three closure facts (C1) to (C3).
2. Rows 1 and 2: immediate from the universal property. Restricted sums also work for nonabelian factors.
3. Row 3: R(H) is characteristic in H, so G/R(H) is an extension of a group in C by an amenable group. Finite index follows through the normal core.
4. Row 4: the ultrafilter exists because the index set is directed. The map to the ultraproduct is well defined because two representatives agree from some index on. The chosen element survives at every later index.
5. Row 4 in words follows after passing to a later stage.
6. Row 5: only the eventual validity of relations is used.
7. Row 6: the graph product of the visible quotients is in C, and every homomorphism to C factors through it.
8. Row 7: folding shows that both copies embed. They meet exactly in the dominion, with both inclusions checked.
9. Row 8: characteristic subgroups of finite index suffice, because N is finitely generated and residually finite.
10. Row 9: one coincidence of two places makes the image of every lamp group abelian, by transitivity. The quotient by the equivalence relation is the stated wreath product.
11. Row 10: checked also for S(B) trivial, L finite, S(L) trivial and B abelian. The theorem of Hayes and Sale (restricted wreath products of countable sofic groups are sofic) is quoted correctly.
12. The reference from row 7 to the text on epimorphisms uses only a definition, so there is no circle.
13. Corrected: "one nontrivial element" in row 10, a citation for the hyperlinear class, and an example for a remark on row 5 that had no proof.
14. The counterparts for MF groups named under Credit were found in the graph for rows 1 and 2 and for the finite-index part of row 3.
15. Not checked: the proofs of the cited closure theorems for free products, graph products, amenable extensions and wreath products.
16. We did not find the table in print.
17. Searches (few or no direct hits, which is weak evidence): web: largest sofic quotient of a group "sofic radical" OR "sofic residual" OR "maximal sofic quotient" free products wreath products; web: Hayes Sale wreath product of two sofic groups is sofic metric approximations of wreath products; arXiv: "sofic radical"; sofic + "largest quotient".
