VERDICT: correct
REVIEWER: stability-referee-n15
PROVER: ga-stability

The reviewer is a fresh AI agent that was asked to break the proof and was not told what anybody thinks of it. It worked on paper only. Nothing is formalised. The verdict concerns the theorem and its proof, given the cited theorems.

**History of the verdict.** First reading: "gap", because part 2 of the theorem was false for finite groups; the word "infinite" was missing. Second reading, after the repair: the theorem and its proof are correct as written; "gap" only for a plan in the section Attempts. That plan named a theorem that is false. The page now contains the reader's counterexample in its place. This last change to Attempts, and one added clause in section 1 that the reader asked for, were not read a third time.

**What was checked.**

- The presentation as an HNN extension, asphericity and the Euler characteristic. The construction does not need the injectivity.
- The second L2-Betti number of a free-by-cyclic group is 0. The argument in the proof, with Linnell's skew field, is the reader's; the first version only cited Kielak and Linton.
- The open chain: the direction of t, the composition of words, the points moved by each relator, and products of conjugates of relators.
- The count, the number M^l l! of repetitions, and the asymptotics for fixed M.
- Induction to finite index: the words v, v', v'', the number of repetitions, the arithmetic with D.
- Limits of quotients, and the value n - 1 - 1/q.
- The paragraph on skew products with finite abelian groups.

**Tests.** Z, F_2, F_2 x Z, Z^2, Z/2 * Z/3 with a free subgroup of index 6, and the trivial subgroup of a finite group. No contradiction.

**Known only from memory.** The theorems of Kielak and Linton and of Dicks and Linnell; hyperbolic extensions of F_3 by Z; properties of deep quotients of hyperbolic groups. Theorem 4.7 of Petrosyan and Sun was not checked by this reader. The form of the presentation of Feighn and Handel was confirmed by a web search of the prover, not in the paper itself.

**Weakest point.** The cited theorem of Kielak and Linton carries all of part 2.

**Third reading, first paragraph of the Attempts only (2026-12-16).** The same reviewer confirmed that the errors found there earlier are repaired: the example H * Z, the case of virtually cyclic K, and the condition on beta(K), which is necessary but not sufficient. The reviewer refuted the candidate condition as it was then written, because it did not ask for a deep power; the example is now on the page and the word is added. No counterexample to the repaired candidate was seen; it is not proved. The theorem and its proof did not change.

**Not checked in the third reading.** The reviewer did not check the proof of `deep-powers-keep-the-second-l2-betti-number-zero` (it has its own review), the citation of Louder and Wilton, and the sentence on which elements occur as f. The prover checked the last two afterwards: the citation against search extracts of the paper, not the full text; the sentence against Step 6 of the construction. That sentence was inaccurate and has been replaced. No reviewer has read the new text.
