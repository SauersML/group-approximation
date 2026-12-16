VERDICT: correct after repairs
REVIEWER: ref-use
PROVER: ga-open

The reader is an AI agent that had not seen the statement or the proof before. No human expert has read it. All repairs named below were then made by the prover; the reader has not looked at the repaired text again. File names and quotations refer to the first version (wild-claim.md, wild-proof.md). The reader checked three claims and one overview page together; this file has the findings for this claim and the reader's list of what was checked.

I tried to break every numbered item and found no counterexample to any item of the three theorems.

# Findings

W1. wild-claim.md: "This page says when that happens." (`X` finite); and in `distinct_from`: "This says for which groups it is finite"
False. The page gives conditions that are sufficient for a finite spectrum, not a characterization. Counterexample to the converse of item 1: the free group `F_2` has one prime, but every neighbourhood of `F_2` contains continuum many of its quotients (bcgs.txt, Corollary 5.4 and 5.B.1; pairwise non-isomorphic ones by the counting argument of wild-proof).
Repair: "This page gives large classes of groups for which that happens."

W2. wild-claim.md: "The arguments for 1 and 2 are easy, and probably known in this or a similar form."
Item 1 is known. bcgs.txt, Lemma 5.2(2): if an infinite independent family of normal subgroups `M_i` of `G` generates its restricted direct product, then `G` is "of intrinsic condensation", that is, a condensation point in the space of its own quotients. The proof is the same. Only the passage from "continuum many quotients" to "pairwise not isomorphic" is added, and it is standard.
Repair: cite Lemma 5.2(2), and use the term "intrinsic condensation" next to "condensation groups".

W3. wild-claim.md: "We looked for items 4 and 5 ... and found no earlier source."
I found no source that states items 4 and 5, but the tool is published. The property of the class `𝒞` in wild-proof is exactly an "equationally noetherian family": D. Groves and M. Hull, Homomorphisms to acylindrically hyperbolic groups I, Trans. AMS 372 (2019), arXiv:1704.03491, Definition A. That the subgroups of `GL_n(R)`, `n` fixed, `R` any commutative ring, form such a family, by Hilbert's basis theorem, is in M. Valiunas, On equationally Noetherian and residually finite groups, J. Algebra 587 (2021), arXiv:2002.11683 (probably Corollary 1.2(iii)). I know both only from search results, so check the numbers.
Repair: cite both, and call items 4 and 5 short consequences.

W4. wild-claim.md, Corollary: "`G` is a direct product of finitely many groups that are not direct products of two nontrivial groups, and these factors are unique"
The trivial group is also not a product of two nontrivial groups, so uniqueness fails by adding factors 1.
Repair: "finitely many nontrivial groups".

W5. wild-claim.md: "For linear groups over fields the number of direct factors is bounded"
The theorem (cdlh.txt, Théorème 13) is for finitely generated linear groups.
Repair: add "finitely generated".

The Corollary follows as stated (with W4): cases 1 and 2 from item 1, NIP from item 2, equationally Noetherian from item 3, `GL_n(R)` from the proof of item 5 because equations without constants pass to subgroups. The consequence for finite simple groups follows too; `PSL_2(p)` has a faithful representation of degree 3. Example 1 of Kassabov and Nikolov is quoted correctly.

# What I checked

In detail, line by line:
- full-proof: Lemma 1, the space `M`, Lemma 2 (both cases), items 1, 2, 3, and section 5 (sections, the lift of `V` to `V''`, the kernel, the gluing).
- wild-proof: (*), items 1 to 5, the Corollary, finite simple factors.
- same-proof: Lemma 1, section 2 (i) to (iii), convergence of both patterns, profinite completion, item 2 in both directions, item 3.
- page: every table row and every sentence that states mathematics.

Citations compared with the text: Juschenko-Monod Theorem A; Grigorchuk-Medynets Theorem 5.1; Nekrashevych 1.1, 1.2, 3.2, 5.5, 5.6; Elek-Monod last section; Ma Theorem A; Matte Bon 1.2 and 1.5; Reid 1.3; Kassabov-Nikolov Example 1; Cornulier-de la Harpe Theorem 13; Bieri-Cornulier-Guyot-Strebel section 5; Osin 2.3, 5.5, 6.5; Nikolov-Segal introduction.

Calculation (reader/chk_alt.py, Schreier-Sims, under one second): the first pattern generates `Alt(n)` for n = 5, 7, 9, 11, 13. The second generates `Alt(n)` for n = 9, 11, 13, 15 and every choice of three lengths that differ by at most 2. All generators are even.

Not checked: Theorem A of `spectrum-of-a-group` (used as given); Dixon-Mortimer section 8.2 (from memory it says what is used); Pyber, Champetier, Thomas-Velickovic, Kionke-Schesler, Sela, Reinfeldt-Weidmann, Baumslag-Myasnikov-Remeslennikov, Facchini et al. and Goswami (not in the folder); pages linked from page.md that are not in the folder.

Novelty of items 2 and 3 of full: one web search, no earlier source found. Cornulier's Bourbaki text on topological full groups is the most likely place that I could not look into. All five allowed searches are used.
