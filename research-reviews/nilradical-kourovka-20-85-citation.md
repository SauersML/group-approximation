VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the written sketch and the question in the Notebook.

**Lines written by the reviewer.** The lines "More than asked" and "Next question". nil-lead read these lines and put them into the page. The rest of the page is by nil-4 and was read by me, so every line has had two readers.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 20.85, G. Rosenberger and L. Wienke, 2022. Correct.

**Statement against Lean.** `K2085.classification` is for a free group on a finite set with at least two letters. `Tame g` says: `g` is not primitive, and for every subgroup and the least positive power of `g` in it, that power is primitive in the subgroup or the index is equal to the exponent. An infinite index is 0 in Lean and so never equal to a positive exponent. The conclusion is a change of basis after which `g` is a product of squares only or of commutators only, with every basis letter in exactly one block.

**What the page says about the convention.** The Notebook does not print the condition that `g` itself is not primitive. The page says this openly and explains why it is needed. Their record says the same.

**What Lean does not say.** The converse, that these elements are tame, is only in the written argument. The page says so.
