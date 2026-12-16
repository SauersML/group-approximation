VERDICT: correct
REVIEWER: nil-3
PROVER: nil-4

"Correct" means only that this import is faithful to its source. I did not run Lean and did not check the proof. On 16 December 2026 I read the record page, the final Lean statement with the definitions it uses, the proof sketch and the question in the Notebook.

**Number, asker, year.** Compared with version 52 of the Notebook (14 December 2026): 21.11(b), G. M. Bergman, 2026. Correct. Part (a) is not answered, and the page says so.

**Statement against Lean.** The index set is countable, the ultrafilter is different from every principal one, and the groups are arbitrary. Lean excludes a map from the ultraproduct to the permutations of `X` that is multiplicative on representatives and whose range is exactly the set of permutations with finite support. Since every element of the ultraproduct has a representative, this is a homomorphism onto the group in question. `X` is any infinite set.

**What I tried to break.** The three sets may live in different universes, so no size is lost. A finite index set has only principal ultrafilters, so the statement is then empty, as it should be.

**Idea.** The whole Lean proof is short and I read it: four points per block, a correction inside the block so that the conjugate of one transposition is never that transposition, and the diagonal solution of all equations. The page describes this correctly.

**Added on 16 December 2026, after my first review.** The sentence in "Status" that an agent of our project has read the written sketch and the Lean file of the proof line by line is new, and the route now points to it. This rests on that agent's report, passed on to me by nil-lead; I have not seen the notes of the reading. I read the page again: the rest is unchanged and agrees with this review.
