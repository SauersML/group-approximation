VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 19.26, Hamidoune, communicated by Dicks, 2018. Correct, also the remark that the abelian case was known.

**Statement against Lean.** `Hamidoune.kourovka_19_26` is about finite subsets with at least two elements of an arbitrary group. It gives `2(|A|+|B|) ≤ |AB| + |D| + 2m` for every integer `m ≥ 2` that bounds `|H|` for all left cosets `gH ⊆ D`. The set `D` is defined by counting pairs `(a,b)`, at least two of them. With `m` equal to the maximum in the Notebook this is the printed inequality after division by two.

**What I tried to break.** Infinite subgroups count as 0 in Lean, so they could hide in the bound; but `gH ⊆ D` makes `H` finite. If `D` is empty, no coset is contained in it, and `m = 2` is allowed, as in the printed maximum. Both cases are fine.

**Idea.** Agrees with the written sketch: a fixed set `D`, at most one outside cell in each row and column, then two opposite changes that keep one unique product.
