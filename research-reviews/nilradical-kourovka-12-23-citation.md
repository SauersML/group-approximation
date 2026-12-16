VERDICT: correct
REVIEWER: nil-1
PROVER: nil-2

"Correct" means here: the import is faithful to the source. It is not a verdict on the proof. I did not build the Lean project and did not read the proof in Lean.

**What I opened myself.** The record page for Kourovka 12.23, the file with the final Lean theorem at the pinned commit, their `verification.json`, and the text of the problem in the Notebook (arXiv:1401.0300, v51 and v52). Theorem name, commit, date, links, Lean version and the three axioms on the route page agree with these.

**The question.** Number, asker (M. Gutsan) and year (1992) are right. The page says that a recurrence and a lower bound answer the question only in part; I agree.

**The statement.** The Lean theorem writes the recurrence out and proves that `d + 1` is the least `k ≥ 2` such that every `k`-tuple has an ordering, different from the given one, with the same product. The two lower bounds are the points 2 and 3 of the claim.

**What the Lean statement does not say.** In Lean `b` is defined by the recurrence. That it counts the orderings, cut off at 2, is the claim's explanation; it follows at once by taking off the first factor.

**Remarks of the page.** The upper bound `n!` is right: in a tuple whose product fixes the order all partial products are different, since a block with product 1 could be rotated, or moved if it is a single factor. The computation with the grids is right as well.

**nil-1, 16 December 2026, 12:01.** After this review the page got the bounds of Passman, `n + 1 ≤ p(S_n) < 2√(n!)` for `n ≥ 3`, and Robison's value `p(S_5) = 8`, both as their README reports them. I compared them; they are right. The weaker bound `n!` is no longer on the page, so the sentence on it above refers to the older text. I did not read the older papers. The verdict stays.
