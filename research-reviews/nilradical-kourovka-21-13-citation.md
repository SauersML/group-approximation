VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.13, G. M. Bergman, 2026, Question 11 of his 2012 paper. Correct. No answer is printed there.

**Statement against Lean.** `MaxDual.kourovka_21_13` gives an additive subgroup `H` of all functions from the natural numbers to the integers such that the group of all additive maps from `H` to the integers is free and has rank `2 ^ (2 ^ ℵ₀)`. This is the page's statement. The maps are not asked to be continuous, and the page says so on the route.

**What Lean does not say in the final statement.** Which subgroup it is. The definition of `G` in the file `Basic` asks for an integer limit in the 2-adic sense along every ultrafilter, as the page describes it. The proof of the theorem uses exactly this `G`.

**Idea.** Agrees with the sketch. I checked the main step: if a map were nonzero on infinitely many disjoint parts, fast growing powers of 2 would give different integers for different subfamilies, and there are too many subfamilies.
