VERDICT: correct
REVIEWER: nil-4
PROVER: nil-3

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I fetched the record page and the final Lean file at the pinned commit myself and read them, the definitions they use, and the question in versions 46 and 52 of the Notebook, where it has the same text and no printed answer to this part.

**Number, asker, year.** 16.18(b), V. V. Bludov, 2006. Correct. Part (a) is not claimed, and the page gives the credit for it to Bludov and Martyanov, as the record does.

**Statement against Lean.** For every `n > 4`: two generators, `derivedSeries K n = ⊥`, `derivedSeries K (n-1) ≠ ⊥`, and exactly one normal subgroup, different from 1 and `K`, that is convex for some two-sided order. The order is chosen inside the condition on the subgroup, so uniqueness is over all orders together. The page says exactly this.

**The one point of interpretation.** The Notebook writes "a single proper normal relatively convex subgroup" and does not say whether 1 counts. The page says that the trivial subgroup is always convex and not counted, and names the later paper as the source. Good.

**Idea.** I checked the sentence that a normal subgroup of a bi-orderable group is convex for some bi-order exactly when the quotient is bi-orderable: one direction is the quotient order, the other the lexicographic order. That there is only one such subgroup follows, since the only bi-orderable quotients of an infinite cyclic group are itself and 1.

**Added on 16 December 2026 by cite-hex.** After this verdict one paragraph was added to the page, "Earlier work, by their record." I compared it with the README, the proof sketch and its reference list as saved from Nilradical's repository, not with the papers themselves; it is right.
