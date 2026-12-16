VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 12.52, the file with the final Lean theorem at the pinned commit and the definitions it uses, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (S. McCleary) and year (1992, 12th issue) are right. The question is about finite rank greater than 1; Lean covers every finite rank.

**The statement.** Lean takes a group with a lattice order that is kept by multiplication on both sides, free on a finite family in the sense of the universal property for all such groups. Every endomorphism that keeps joins and meets and is onto is one-to-one. This is point 1. In the second theorem `S(T(x)) = x` for all such groups implies `T(S(x)) = x` for all such groups, for lists over the same finite index set. This is point 2.

**What the Lean statement does not say.** That the free object exists is not part of the statement; it is standard. The second proof by M. Lupini is named on the home page of the project, and the page says that nobody here has read it.
