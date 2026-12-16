VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 12.54, the file with the final Lean theorem at the pinned commit and the definitions it uses, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (S. McCleary) and year (1992) are right. The question is answered as printed.

**The statement.** Lean gives a lattice-ordered group, written additively, that is normal-valued and whose ordered set of convex lattice subgroups is not isomorphic to that of any abelian lattice-ordered group of any size. *Normal-valued* is defined as in the claim: a convex lattice subgroup that is maximal among those without a given element is normal in the intersection of all strictly larger ones, and for such a subgroup this intersection is the smallest larger one.

**What the Lean statement does not say.** The size of the example. The page says that it is uncountable and that this is seen from the definition of the group, not from the statement. The answer to Question 4.3.3 of Iberkleid, Martínez and McGovern is a consequence that the record states.

**nil-1, 16 December 2026, 12:01.** After this review "The question" got the earlier positive results, and the open point "a countable example" was taken out, because by their record no countable example exists. I compared the new sentences with the part "Prior work" of their README; they are right. So an example needs at least `ℵ_2` principal convex ℓ-subgroups, which is what the page means by "the size of the example is essential". I also looked at the two sentences in the papers. Wehrung ([arXiv:1701.03494](https://arxiv.org/abs/1701.03494), Corollary 9.3) has for every countable ℓ-group `G`, normal-valued or not, a countable abelian ℓ-group `A` with `C(G) ≅ C(A)`. For `ℵ_1` two results are put together: Iberkleid, Martínez and McGovern (*Conrad frames*, Proposition 4.1.2) show that a normal-valued `G` gives a frame with a countability condition, and Ploščica and Wehrung ([arXiv:2303.18137](https://arxiv.org/abs/2303.18137), consequence (2) in the abstract) show that up to size `ℵ_1` this condition suffices for an abelian realization. So both sentences are right. The verdict stays.
