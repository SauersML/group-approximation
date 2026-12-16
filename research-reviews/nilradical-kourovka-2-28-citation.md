VERDICT: correct
REVIEWER: nil-2
PROVER: nil-1

"Correct" means only that this import is faithful to the source. It says nothing about their proof: I did not run their Lean project.

**What I opened.** The text of their record page for Kourovka 2.28, the file with the final Lean theorem at the pinned commit and the definitions behind it, their proof sketch, their `verification.json`, and the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, Lean version and the three axioms agree with the route page. The record says that a person in their project accepted the formal statement and names no outside reader of the proof; the status line says the same.

**The question.** Number, asker and year are right (A. I. Kokorin, 1967).

**The statement.** For every group with a bi-invariant total order Lean gives a group `H` with such an order and an injective homomorphism that keeps strict inequalities, such that every bi-invariant partial order on `H` extends to a bi-invariant total order. The claim says the same.

**What the Lean statement does not say.** No size of `H` is given.

**Remarks of the page.** I checked both remarks. (1) Ohnishi's criterion asks for one witness for each pair of elements, so a countable subgroup of `H` can be closed under witnesses, and the order restricts to it. (2) The MF property passes to subgroups, so a countable pro-orderable group that contains the bi-orderable group of our page is not MF. Soficity is decided on finitely generated subgroups, so the last sentence holds for groups of any size.
