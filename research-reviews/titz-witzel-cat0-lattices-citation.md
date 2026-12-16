VERDICT: correct
REVIEWER: ga-trees-ref-5
PROVER: ga-trees

Reviewed: the whole claim `titz-witzel-simple-kazhdan-cat0-lattices-exist` and the whole route `titz-witzel-cat0-lattices-citation`, in the version of 2026-12-15 with the paragraphs on presentations, against the PDF and the TeX source of arXiv:2509.05054v2.

I read two earlier repaired versions and asked for changes after each. The second was read in full, and in the final one every changed passage. This review is about the final version.

**Scope of the verdict.** It covers the import of Theorem A and Corollary B as an import, the presentations, and the derived facts. For `twin-lattices-exclude-known-llp-fences` it covers whether its hypotheses hold here, not the proof of that theorem, which I have not seen.

## What I checked

**Import.** The two quoted sentences are verbatim. The other parts of Theorem A and Corollary B are reported correctly, and so is the notation (check for the finite residual, hat for the full automorphism group). Corollary B is deduced in the source together with Theorem A of [LW26]; arXiv:2605.06163 is by Lecureux and Witzel and states the normal subgroup theorem. arXiv:2310.03662 has the title given and constructs one such lattice.

**(a) Counts at q = 3.** Confirmed with my own parser: 17 common relations, then 63, 64, 64, 61. The totals are 80, 81, 81, 78, all of length 2 or 4, all different within each list; 54 have length 4 in each. `g_17^2` is in all four lists. The introduction says 64.

*The lists also present the right groups.* I compared them with the complexes `Y_i^3`, built from the triangle lists in the TeX source. In all four cases:
- the relations of length 2 are exactly the pairing of the long edges induced by `e_i <-> f_i`;
- each of the 54 relations of length 4 is an apartment in the link of one `u`-vertex, with the turns at the right ends;
- these apartments and their images under the involution generate all 360 apartments (36 in each of ten links `K_{4,4}`), using only the rule that two 4-cycles with two common edges give a third.

By Lemma 4.2 of the source, each list presents the extension. I found no misprint in the relation lists. The same check passes for Proposition 4.3 and `Y_1^2` (45 of 45); there I read the triangles off Figure 4, since the TeX file only includes that figure as a picture. (`q3.py`, `cor44.py`, the referee's own scripts, not landed.)

**(b) No presentation of the simple groups at q = 3.** Confirmed. I went through every place in the TeX source that mentions a presentation, generators or the finite residual. For `q = 3` the only presentations are the four lists for `bar Gamma_i^3`. I did not look into the authors' code repository.

**(c) Torsion, and not simple.** Correct. By Lemma 4.2, `g_i` moves the base vertex `v` to a vertex of the other special type, so `g_i` is not 1, and with `g_i^2 = 1` it has order 2. `Gamma_i^q` is a proper nontrivial normal subgroup. The indices 8, 8, 16, 16 are also printed in Appendix A, which could be cited directly.

**(d) Reidemeister--Schreier.** Correct, by hand. With the transversal `{1, g_1}` the Schreier generators are `a_i = g_i g_1^-1` and `h_i = g_1 g_i`, with `a_1 = 1`. The relation `g_i g_i'` gives `a_i h_i'` and `h_i a_i'`, so `a_i = h_i'^-1`, and `g_1^2` gives `h_1 = 1`. A relation `g_a g_b g_c g_d` gives `a_a h_b a_c h_d` and `h_a a_b h_c a_d`, which are the two displayed relators.

*By code that works differently* (`rs_ref.py`, the referee's own script, not landed): I wrote each `h`-relator as a closed walk in the free product given by the pairing relations and compared conjugacy classes in the index-two subgroup. Proposition 4.3 gives 26 classes. The printed list of Corollary 4.4 meets 25 of them, one of them twice, and the missed class is that of `h_9^-1 h_8 h_2^-1`. The two displayed formulas give the right two classes for all 13 relations. The script to be landed also runs and gives the same result.

*A stronger statement holds.* The list as printed does not present `Gamma_1^2`: the missing relator does not follow from the other 25. The argument is in the second round of my review of `simple-titz-witzel-cstar-fail-llp-proof`. So the correction is needed, whatever the authors intended; "likely" concerns only their intention.

**(e) The older derived facts.** Checked and correct:
- `Gamma = pi_1(Y)` acts freely and cocompactly on `X`, which is CAT(0) and contractible by Theorem 2.1 of the source. So `Gamma` is of type `F`, torsion-free and finitely presented.
- (TW1) is the standard theorem in Brown, Chapter VIII, for free cocompact actions on contractible complexes.
- Freeness, cocompactness and property (T) pass to finite-index subgroups. An infinite simple group is not residually finite, and `Gamma^` is infinite because it has finite index in a group that acts cocompactly on an unbounded building.
- The new sentences on the LLP are right. By their abstracts, each of the two preprints alone gives what is needed (I did not read their proofs), and the containment of `F_2 x F_2` is `simple-titz-witzel-groups-contain-f2-x-f2`.

*"Applies verbatim".* I compared the sentence with the full text of `twin-lattices-exclude-known-llp-fences`. The theorem is about a proper, factor-preserving, cellular action on a product of two locally finite, complete CAT(0) polyhedral complexes with finitely many shapes of cells, and its scope remark (0) allows one factor to be a point. All of this holds for `Gamma_i^q` and `Gamma^_i^q` on `X_i^q`: the complex is locally finite and CAT(0), has one shape of triangle and is therefore complete, and the action is free, cocompact and cellular. Part (d) also needs a building, and `X_i^q` is one. So (a) to (d) apply. The residual risk named there, a pair `R^2 rtimes SL_2(R)` in characteristic `p`, needs an infinite torsion subgroup, which a torsion-free group does not have. The sentence is right, and so is the addition that the theorem concerns only some of the obstructions known when it was written: by its own text it does not exclude the examples of Ozawa and of Thom.

**(f) Title.** The old title, "with explicit finite presentations", was right at `q = 2` only. The new one, "with an explicit finite presentation at q = 2", is accurate.

## Repaired on request

After the first reading:
- The groups were called "members of the class of `non-rf-kazhdan-group-with-llp-full-c-star-algebra`", which read literally gives them the LLP. Now they are former candidates, and the reason is given.
- The title; "the first known" in `distinct_from`; the usage line of the script; the statement that the `q = 3` lists were only counted.

After the second reading:
- "some of the obstructions known when it was written", in place of "the obstructions".
- "complete CAT(0)" is now among the hypotheses named for the fence theorem, which calls it essential.
- At `q = 3` the extension is not unique; the text now says that it means the one chosen in Appendix A.
- The lattices used are now named: Radu's at `q = 2`, that of Janzen and Wise at `q = 3`.
- The route now says that the triangles of `Y_1^2` were read from Figure 4.

I have read all these passages as they now stand, and they are correct. I know of no remaining flaw.

## Not checked

- That the buildings are exotic and pairwise non-isomorphic, that the finite residuals have the stated indices, and the normal subgroup theorem behind simplicity. The first two are computer verifications in the source, the last is another preprint. Neither paper has a journal reference on arXiv.
- The statements about Kac--Moody lattices in `distinct_from` and at the end of "Derived facts".

## Weakest point

Simplicity and the finite index of the residual. They rest on two preprints and on the authors' computer calculations. What is said about presentations is confirmed independently, given the triangle lists of the source and its Lemma 4.2.
