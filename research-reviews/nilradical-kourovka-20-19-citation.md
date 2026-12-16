VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 20.19, P.-E. Caprace, 2022. Correct.

**Statement against Lean.** `Commensurated H` says for every `g` that `H ∩ gHg^{-1}` has finite index in `H`; the index is taken inside `H`, as in the Notebook. The theorem gives two infinite subgroups of the free group on two letters with trivial intersection. The second theorem, `exists_letter_bias`, is as described: the subgroup contains `b`, and every nontrivial element has strictly more letters `b` than `a`, both signs counted.

**Status line.** It differs from the other pages, correctly: for this result the record lists a clean build and a kernel replay, but neither Comparator nor Nanoda.

**Remarks that are not in the source.** The page marks the discrete embedding into the product of two completions as our own. It is right: the preimage of the product of the two compact open subgroups is `A ∩ B = 1`, so the image is discrete and the map is injective. The last sentence is also right: a finitely generated infinite commensurated subgroup of a free group has finite index, and then it meets the other subgroup in an infinite group.
