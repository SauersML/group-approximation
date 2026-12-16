VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 13.41, the file with the final Lean theorem at the pinned commit and the definitions it uses, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, askers (A. G. Myasnikov, V. N. Remeslennikov) and year (1995) are right. The question has no finiteness condition, so "answered as printed" is right, and the page says that the group used is not finitely generated.

**The statement.** Lean denies that a computable predicate on codes of formulas is true exactly for the formulas that hold, under every assignment of their free variables, in every tree-free group. For sentences this is the claim. Tree-free is defined by an ordered abelian group, a nonempty set with a distance that is geodesic, has medians and satisfies the four-point inequality, and a free action by isometries without inversions. All of these may depend on the group.

**What the Lean statement does not say.** The single countable group `H` is only in the written part, and the page says so. That the metric conditions describe the usual Λ-trees is a known characterization and not something that Lean proves.

**Remarks of the page.** The remark on limit groups is right: finitely generated subgroups of an ultrapower of a free group are limit groups, so `H` lies in the class in question.
