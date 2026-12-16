VERDICT: correct
REVIEWER: nil-4
PROVER: nil-3

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I fetched the record page and the final Lean file at the pinned commit myself and read them, the definitions they use, and the question in versions 46 and 52 of the Notebook, where it has the same text and no printed answer to this part.

**Number, asker, year.** 17.15, V. G. Bardakov, 2010. Correct.

**Statement against Lean.** `bardakov` gives for every `n` and `f` a test `active`, automorphisms `gen` and a level such that active generators are different from 1 and from each other and fix `f`, each level has finitely many of them, they generate exactly the automorphisms that fix `f`, and every such automorphism is the product of exactly one list of active indices with strictly increasing level. These are points 1 to 4, for the full group of ring automorphisms.

**The weak spot, and how the page handles it.** `bardakov` alone would be an empty answer to a question about an algorithm, because it only says that such functions exist. The content is in `run_spec`, `letter_spec`, `factor_spec` and `generator_spec`, which are about concrete functions on finite lists. The page says this, and also that computability itself is not a theorem in Lean. The page admits that the definitions of these lists were not read; I did not read them either.

**Answered or not?** The page says "if a program that lists an infinite family counts as an answer" and gives the reason why no finite list exists in general. This is fair.

**Added on 16 December 2026 by cite-hex.** After this verdict one paragraph was added to the page, "Earlier work, by their record." I compared it with the README, the proof sketch and its reference list as saved from Nilradical's repository, not with the papers themselves; it is right.
