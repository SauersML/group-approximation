VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.122, P. Shumyatsky, 2026. Correct.

**Statement against Lean.** `K21122.kourovka_21_122` gives a compact, Hausdorff, totally disconnected topological group, that is, a profinite group, in which the set of all `x^4` is infinite and countable. The question asks whether the set of values of a word is always finite or at least of the size of the continuum. One word and one group are enough for the answer no.

**What Lean does not say.** The description as a closed subgroup of a product of finite 2-groups is not in the final statement; it is in the construction in the same file. The page says so.

**Idea.** I checked it by hand from the description: the list of the element at place `n` repeats the earlier further bits, so its fourth power is nontrivial exactly at the first place where the further bit is 1. Hence there is one value for each place, and the value 1.
