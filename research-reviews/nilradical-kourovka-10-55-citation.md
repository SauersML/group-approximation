VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 10.55, the file with the final Lean theorem at the pinned commit and the definitions it uses (the definitions in the copy that nil-2 had fetched), their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number and year (1986) are right. The question is A. Mader's, communicated by S. V. Rychkov, and the page says both.

**The statement.** Lean proves for every abelian `p`-group: slender over its endomorphism ring if and only if there is no complete chain and the two matrix tests hold. I compared the three definitions with the three points of the claim: the chain is of nonzero fully invariant subgroups of `A[p]` with intersection 0; the rows of `T` are finite; the entry at `d` acts as the identity on `A[p]`, or on `A/pA` in the third point; each row of `T s_n` acts as 0 for all large `n`; in the third point the solutions are taken from the elements of `A[p]` that every endomorphism with image in `pA` kills. They agree.

**What the Lean statement does not say.** It gives no list of groups and no test by the usual invariants. The page says that the matrices may be infinite and that one has to find them.
