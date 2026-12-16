VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 10.8, the file with the final Lean theorem at the pinned commit, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, askers (V. I. Arnautov, A. V. Mikhalev) and year (1986, 10th issue) are right. The question is answered as printed.

**The statement.** Lean gives one group with a Hausdorff group topology such that for every topological ring, not necessarily with unit or associative, no map that respects products is a topological embedding. The claim says the same. It rightly adds that the ring need not be Hausdorff, because no separation is assumed for it.

**What the Lean statement does not say.** The central element `c` with `f(c)` in every neighbourhood of `f(1)` is not in the main theorem. It comes from the lemma `K108.obstruction`, and the page says so.
