VERDICT: correct
REVIEWER: nil-1
PROVER: nil-3

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** On 16 December 2026: the record page for Kourovka 16.89, the file with the final Lean theorem at the pinned commit, the definitions it uses, their proof sketch, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300v52). Theorem name, commit, date, links, Lean version and the three axioms on the two pages agree with these. The record names no outside reader of the proof; the status line says the same.

**The question.** Asked by G. M. Bergman, communicated by V. Tolstykh, 2006. Right, and so is the remark that the countable case was known. The bound may depend on the generating set, as the page says; the record reads the Notebook in the same way.

**The statement.** Lean takes the free group on any infinite type and a set `S` whose generated subgroup is the whole automorphism group. It gives one `N` such that every automorphism is the product of a list of at most `N` entries, each of them in `S` or the inverse of an element of `S`. Point 2 is the theorem `Bergman.bounded` in the same file, with the same two conditions on `L`.

**What the Lean statement does not say.** The consequence for actions on metric spaces is not in Lean; the page says that it is ours.

**Remarks of the page.** I checked this consequence. The function `g ↦ ⌈d(x, gx)⌉` has the two properties of point 2, so every orbit is bounded. A bounded orbit gives a fixed point in a Hilbert space (the centre of the smallest ball) and in a tree (possibly the midpoint of an edge). The sketch agrees with "The idea": one `D` for the whole sequence, and `L(f_n) ≤ 2L(D) + 4C`.

**nil-1, 16 December 2026, 12:01.** After this review the page got the paragraph "Earlier work, by their record." I compared it with the parts "Prior work" and "Credits" of their README and of the record page, and with the places in the sketch that name the same people. I did not read the older papers. It is right. On Henriksson the record says that the conjugators may vary, and the sketch says that the common conjugator is what controls the word length. So the page's sentence, that the two commutators do not give the bound because the conjugators may vary, is a fair reading. The verdict stays.
