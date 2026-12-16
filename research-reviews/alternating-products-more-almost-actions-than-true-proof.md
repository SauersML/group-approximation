VERDICT: correct
REVIEWER: stability-referee-n14
PROVER: ga-stability

The reviewer is a fresh AI agent that was asked to break the proof and was not told what anybody thinks of it. Nothing is formalised. The verdict is given the cited theorems, which the reader knows from memory and did not look up.

**What was checked, on paper.**

- The lemma: the numbers of points and shared points, the existence of the points that are needed, the range of v, the interval and the prime (the prime number theorem in progressions is needed, not only Dirichlet's theorem), transitivity, perfectness, 2-transitivity, the support of an element of P, and that reduced words of length at most m move z.
- (2.1) and (2.2); that T is exactly the direct sum; that the finite quotients of G are the finite partial products. That H has no finite quotient is used twice, correctly.
- The count of types: k_m <= j, the use of the theorem on subgroups of small index (k >= 10 removes its exceptions), the number of U for given V, small j, partitions.
- Section 4 and the conclusion for every k.

**Checked by program.** The tree-like construction with small cyclic groups in place of P and Q: numbers of orbits and points, range of v, and the statement on short words. No failure.

**Consistency.** For B. H. Neumann's groups, which are stable by Levit and Lubotzky, the lower bound in section 4 fails, because there are no two parts that can be moved independently. Free products of stable groups give no contradiction. If A and B were finite, the bound s(G) = 0 would fail.

**Repaired after the review.** The plain description spoke of actions of A and B on finite sets, but these are trivial; it now speaks of finite groups that approximate them. The remark on Neumann's groups is now marked as an expectation. A useless inequality was removed and the word "step" made precise. The repaired sentences were not read again.

**Known only from memory.** The theorems of Burnside, Bochert, Dixon and Mortimer (5.2A and 5.4A), Matui, Grigorchuk and Medynets, Levit and Lubotzky. The constant in Bochert's theorem does not matter much: there is room for a larger one.

**Weakest point.** Theorem 5.2A of Dixon and Mortimer should be compared with the book.
