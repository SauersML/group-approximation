VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.16, G. M. Bergman, 2026. Correct. The Notebook says that no common bound for all generating sets is wanted; the page and Lean agree with this.

**Statement against Lean.** `Width.kourovka_21_16` gives one group. First part: for every set `S` such that every element is a product of a list with entries in `S` or inverse to entries in `S`, there is one bound `n` for all elements. Second part: one set `S` such that every element is a product of a list with entries in `S`, and for every `n` some element needs more than `n`. The empty list is allowed, which is the monoid convention.

**What Lean does not say.** The group is not described in the final statement, and the page does not claim this. The page adds that a countable example is impossible. That is right: by 18.83 every countable infinite group has a generating set with unbounded word length, against the first part.

**Idea.** Agrees with the written sketch: a product of one far-moving generator, its inverse and two elements of the stabilizer; then a rotation of order `n + 2` whose inverse is expensive.
