VERDICT: correct
REVIEWER: ga-flows-referee-burn16
PROVER: ga-flows

Two AI readers, each started fresh with only the statement and the proof, and not told what the prover thinks. Both returned "correct".

**First reader (burn16): Sections 0 to 4, and the combinatorics of the relator R in Section 5.** Checked the reductions, the words of Lemma 1, the walk, the passage from powers of W to powers of chunks, and the game. Small computer tests of Lemma 1, the junctions, the powers, the game and the relator all passed. It suggested eight corrections of wording and constants; none changed the result, and all were made.

**Second reader (burn17): Section 5, that is the application of Coulon and Gruber, and the sentences on literature.** Checked:

- the critical exponent depends only on p and r, so it is fixed before n, A, W and R, and A may be any group of exponent n;
- the small cancellation condition and the condition on powers for Γ, the latter directly, by Fine and Wilf;
- elliptic elements, no even torsion, not elementary, and W ≠ 1 in Q;
- the bounds 33λ*, 15λ*, 6λ* and 162. In a test with six small relators from simulated walks the longest piece was at most 0.027|R| and the highest power 5.5. These sizes are far below those in the proof.

It suggested three corrections: name the generating sets of the factors, treat words that are not cyclically reduced in the free product and incomplete first and last syllables, and be more exact in the statement page. All were made after its report.

**Weakest point.** The step rests on Theorem 6.2 of Coulon and Gruber with constants that do not depend on the group. This uniformity comes from their Proposition 4.3, which they quote from an earlier paper of Coulon. The reader followed how the constants depend on each other, but did not check that proposition.

**Not checked.** The corrected sentences were not read again. This includes the cases (a), (b) and (c) under "Powers that can be read on Γ", which carry out the second reader's suggestion. The proofs in the cited papers were not checked. Greendlinger's lemma over free products was compared with memory only, not with the book. The readers made no search for earlier results; the prover made a short one.
