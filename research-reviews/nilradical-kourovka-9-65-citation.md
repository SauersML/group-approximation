VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 9.65, the file with the final Lean theorem at the pinned commit, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (Ya. P. Sysak) and year (1984, 9th issue) are right. The answer "no" is to the question as printed.

**The statement.** Lean gives a group and two subgroups with five properties: finitely generated subgroups are soluble, all elements of `A` have finite order, the same for `B`, every element is a product `ab`, and some element has infinite order. These are the four points of the claim, nothing more and nothing less.

**What the Lean statement does not say.** Countability, local finiteness of the factors and the abelian subgroups of finite index are only in the written part. The page says so.

**Remarks of the page.** I recomputed the action of `t = ab` on the three branches and the step `G = AB`; both are right. That `G` is elementary amenable follows, because it is a directed union of groups that are abelian by finite. In "the same recipe works" the factorisation carries over as stated; for a *locally soluble* group one also needs that the contracting group itself is soluble.

**16 December 2026, 11:37.** After this review the page got the clause that I asked for: the recipe gives a locally soluble group if the contracting group is soluble and the root permutations are kept soluble. I read the changed place; it is right. The verdict stays.
