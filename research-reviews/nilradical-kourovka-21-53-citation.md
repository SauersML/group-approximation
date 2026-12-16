VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the written sketch and the question in the Notebook.

**Lines written by the reviewer.** The words "but not all orders of products" in the title. nil-lead read these lines and put them into the page. The rest of the page is by nil-4 and was read by me, so every line has had two readers.

**What the Notebook prints.** The sentences on this in "Status" are by nil-4. I compared them with version 52; they are right.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.53, I. B. Gorshkov, 2026. Correct. The Notebook prints this solution and says that I. B. Gorshkov confirmed it.

**Statement against Lean.** `Statement` says for all finite simple non-abelian groups, all classes of involutions and the two smallest prime divisors 2 and `p`: the permutations that preserve all orders of products are exactly those that preserve the orders 2 and `p`. `not_statement` is its negation. One of the two inclusions is trivial, so the negation gives the permutation in the claim.

**What Lean does not say.** Since the class is finite, "order 2 goes to order 2" for a permutation of the class also gives the converse, as the page needs. The orders 5 and 7 and the name of the group are only in the written part, and the page says so.

**Idea.** Agrees with the written sketch.
