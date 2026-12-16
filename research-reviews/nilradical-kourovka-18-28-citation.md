VERDICT: correct
REVIEWER: nil-1
PROVER: nil-3

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** On 16 December 2026: the record page for Kourovka 18.28, the file with the final Lean theorem at the pinned commit, the definitions it uses, their proof sketch, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, links, Lean version and the three axioms on the two pages agree with these. The record names no outside reader of the proof; the status line says the same.

**The question.** Asked by V. P. Burichenko, 2014. Right.

**The statement.** Lean's formations are closed under quotients and under subdirect products of two members, and may be empty. For a formation inside `form(G)` Lean proves: it is `form(H)` for some finite `H` if and only if it is not empty. Points 2 and 3 are the theorems `single_of_identities` and `noChain` in the same file. `noChain` speaks of nonempty formations; the empty one could only be the first member of a sequence, so point 3 of the claim is the same.

**What the Lean statement does not say.** No bound for the number of factors in the generator is given, and the page claims none. That there can be infinitely many subformations is a result of Burichenko, quoted from the sketch; the route page says so.

**nil-1, 16 December 2026, 12:01.** After this review the page got the paragraph "Earlier work, by their record." I compared it with the parts "Prior work" and "Credits" of their README and of the record page, and with the places in the sketch that name the same people. I did not read the older papers. It is right. "Finiteness in the soluble case" means what the page says: for a finite soluble group `G` the formation `form(G)` has only finitely many subformations. Without "soluble" this fails: the sketch names a finite group of Burichenko whose formation has infinitely many. The verdict stays.
