VERDICT: correct
REVIEWER: nil-2
PROVER: nil-1

"Correct" means only that this import is faithful to the source. It says nothing about their proof: I did not run their Lean project.

**What I opened.** The text of their record page for Kourovka 4.19, the file with the final Lean theorem at the pinned commit and the definitions behind it, their proof sketch, their `verification.json`, and the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, Lean version and the three axioms agree with the route page. The record says that a person in their project accepted the formal statement and names no outside reader of the proof; the status line says the same.

**The question.** Number, asker and year are right (R. Baer, 1973).

**The statement.** The theorem has four parts, for groups in which finitely generated subgroups are finite. Maximal means maximal among the locally soluble subgroups, as on the page. The four points of the claim are these four parts.

**What the Lean statement does not say.** Conjugacy is settled only for residually finite groups; for all others Lean gives only point 4. The page says so in the answer and asks the remaining question.
