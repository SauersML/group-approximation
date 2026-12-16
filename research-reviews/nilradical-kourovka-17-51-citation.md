VERDICT: correct
REVIEWER: nil-4
PROVER: nil-3

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I fetched the record page and the final Lean file at the pinned commit myself and read them, the definitions they use, and the question in versions 46 and 52 of the Notebook, where it has the same text and no printed answer to this part.

**Number, asker, year.** 17.51, E. G. Zelenyuk and I. V. Protasov, 2010. Correct.

**Statement against Lean.** For a Hausdorff topological group that is not discrete and has no open countable subgroup in which every element squares to 1 there is a map to the natural numbers all of whose fibres are dense. The fibres are the sets `A_0, A_1, …` of the page, and they are nonempty because they are dense. The second theorem gives a dense set with dense complement.

**The difference to the printed question.** The Notebook does not say "Hausdorff". Lean assumes it, and the page says so in the title and in the text, with the reason their record gives. Good.

**What I tried to break.** Lean excludes subgroups in which `x² = 1` for all elements, and this includes the trivial group; an open trivial subgroup would make the group discrete, which is excluded anyway. So the hypothesis is the one of the Notebook.

**Idea.** Agrees with the record: finitely many against countably many dense sets by a theorem of Illanes, then a coding of elements by words of coset representatives.

**Added on 16 December 2026 by cite-hex.** After this verdict one paragraph was added to the page, "Earlier work, by their record." I compared it with the README, the proof sketch and its reference list as saved from Nilradical's repository, not with the papers themselves; it is right.
