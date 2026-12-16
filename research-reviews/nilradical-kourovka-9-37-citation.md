VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 9.37, the file with the final Lean theorem at the pinned commit, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (Yu. N. Mukhin) and year (1984) are right. The words of the question are explained in Mukhin's sense, as the record does.

**The statement.** Lean gives a locally compact Hausdorff group with a compact set that generates it even algebraically; every closed subgroup that is the closure of a finitely generated one is soluble; one element that is not 1 is sent to 1 by every homomorphism to a soluble group, with no continuity assumed. These are the three points of the claim.

**What the Lean statement does not say.** The words "inductively prosoluble" and "prosoluble" do not occur in it. The step from point 3 to "not prosoluble" is short and is explained on the route page: the projections of an inverse limit separate points. The written proof takes the field action from Camina's theorem, the Lean proof builds one directly.

**Remarks of the page.** "The same recipe" is right: if a translation survives, all translations do, because they are conjugate; and then no field automorphism from `P` is killed, since its commutators with translations are translations. So `P` embeds in the image.

**16 December 2026, 11:48.** After this review the page got the remark that the Lean proof builds a field with the action directly, while the written proof uses Camina's theorem. I read it; it is right. The verdict stays.
