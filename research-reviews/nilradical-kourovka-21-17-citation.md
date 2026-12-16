VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.17, G. M. Bergman, 2026, Question 27 of his 1989 paper. Correct. No answer is printed there.

**Statement against Lean.** `Bergman.kourovka_21_17` gives `G` with commutative commutator subgroup and `T`, a homomorphic image of a subgroup of a finite power of `G`. For every index type, every family of subgroups of `G` and every surjection from the full product to a group `Q`, no homomorphism from `T` to `Q` is injective. With the class that consists of `G` alone this is the negative answer to the printed question.

**What Lean does not say in the final statement.** The order 625 and the five copies; the page says so.

**Idea.** I checked the numbers in the sketch: modulo functions made of `t²` and `t³` the three premises hold, and the conclusion is `4t`. A linear function on the field with five elements is not a combination of `t²` and `t³`, because a polynomial of degree below 5 is determined by its values.
