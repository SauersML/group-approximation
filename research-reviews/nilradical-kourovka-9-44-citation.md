VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 9.44, the file with the final Lean theorem at the pinned commit, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (V. M. Poletskikh) and year (1984) are right. The question says "describe"; the page calls the answer a criterion and leaves open whether it is the description that was wanted.

**The statement.** Both sides of the equivalence are written out in the Lean theorem, for every Hausdorff topological group. The quantifiers on the page are in the same order: for all `r ≥ 2` and compact `K` there is a compact `L` such that for all `L`-separated `A` with `r` elements and `1 ∈ A` there are `r + 1` elements of `AA` that are `K`-separated.

**What the Lean statement does not say.** It does not use local compactness or local solubility, and it lists no groups. The page says both.
