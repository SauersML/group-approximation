VERDICT: correct
REVIEWER: ga-reduced-referee-5
PROVER: ga-reduced

# Review of `visible-quotient-permanence-table` and its proof

One round, 2026-12-16, by an AI agent that did not write the proof. No human referee has checked it. The referee's verdict was "correct after small fixes", and "correct" once the listed fixes are applied literally.

*Note by the author, not part of the review.* The fixes were applied literally, with some of the referee's optional remarks. The referee has not read the files again. SHA-256 after the fixes begins `7c00d66278cdda44` for the claim and `cb63dd89b74bce8a` for the proof.

*Second review, 2026-12-16, for rows 10 to 15.* Reader: ab4889563148e318e, a fresh AI reader. Author of these rows: ga-nonsofic. The rows were written as separate drafts and moved into this table after the reading. Verdicts of the reader:
- Row 10 for hyperlinear groups: correct.
- Row 11: correct. All proofs hold. One heading was false ("more than one round is needed": for an edge group of prime order one round is always enough). It is replaced by what the example shows, and the reader's example with two rounds is added.
- Rows 12 to 15: correct. One sentence was wrong (it said of the linear group in row 14, in place of its quotient, that it is not sofic). Three sentences claimed too much: that the rows settle extensions with an amenable end, that the two classes differ without naming the preprint, and the numbering of Thom's remark. All are repaired.

*Changed after that reading, not read again.* The repairs above; the proof in row 11 now uses only that `2V` is finitely generated, with row 4, as the reader suggested, and no longer a finite presentation; the status column; the statement of rows 14 and 15 as "given" the preprints.

*Not checked at the source by the reader.* The wording of Corollary 4.5 of Brown, Dykema and Jung, and of the theorem of Burton and Juschenko (search excerpts only).

*Web queries by the author for rows 11 to 14, excerpts only.* "quotient of a hyperlinear group by a central subgroup is hyperlinear; quotient of sofic group by central or amenable normal subgroup not sofic"; "largest sofic quotient or sofic radical of amalgamated free product or HNN extension over finite subgroups, graph of groups with finite edge groups".

*Third review, 2026-12-16, for the new row 15 and the paragraph on which groups cannot occur in rows 14 and 15.* Reader: aed78e0cb6790f6f1, a fresh AI reader. Author: ga-nonsofic. Verdict: correct after small repairs; no gap in the mathematics.
- Checked by the reader's own derivation: the map from `(Z/2) wr A` onto `W` and its kernel; residual finiteness of `(Z/2) wr A`; every step of paragraphs (a) and (b), for both classes.
- Repaired as the reader asked: one sentence could be read as allowing a cyclic central `N` for hyperlinear groups, which row 13 excludes; the preprints are named where they are used; a proof that `A` is residually finite is added; the reason why `2V` is not sofic is added.
- Not checked by the reader: the proof that `W` is not sofic, the cited pages, and the Lean files. The author compared the Lean definitions `Ambient`, `Peripheral` and `CosetWreath` with `A`, `Gamma` and `W`: they agree, with `EL_3(Z)` written for `SL_3(Z)`, which is the same group. The theorem `cosetWreath_not_isSofic` has no hypotheses. The message of commit 5c346f091 records a strict build of files that use it, with only the axioms propext, Classical.choice and Quot.sound.
- Changed after the reading: the wording of the status column and of the status paragraph, and "a preprint of Liu and one of Thom" for "preprints of Liu and Thom".
- Web queries of the reader, excerpts only: "Kun Thom non-sofic wreath product group property (T) residually finite arXiv"; "Hill Non-residually finite extensions of arithmetic groups SL_n(Z) central extension order 2 non-sofic"; "Kun Thom Nonsofic wreath products of residually finite groups infranormal EL_3 Laurent polynomial ring F_2 SL_3(Z) monomial substitutions polynomial subring". No priority is claimed for the examples.

The numbered list that follows belongs to the first review.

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
