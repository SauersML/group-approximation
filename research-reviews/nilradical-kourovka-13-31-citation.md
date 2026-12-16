VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 13.31, the file with the final Lean theorem at the pinned commit and the definitions it uses, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (P. J. Cameron) and year (1995) are right. The negative answer is to the question as printed.

**The statement.** For every `t` Lean gives a finite set with a primitive group that has a base of three points, no base of two points, and a run of the greedy algorithm of length at least `t` that ends with the trivial group. In each step the chosen point lies in a largest orbit of the present stabilizer, and this orbit has more than one point. The claim says the same.

**What the Lean statement does not say.** That no function of the base size is a bound is a consequence, seen by looking at base size 3. The sentence that the greedy algorithm is always right for a base of two points is not in Lean; it is easy and it is in their sketch.
