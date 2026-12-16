VERDICT: correct
REVIEWER: fresh-referee-routes-1
PROVER: ga-uses

The reader was one AI agent that had not written any of these pages. On 16 December 2026 it read five proofs in one go. This file holds its report on this one, shortened, with a note on what was done about each remark.

**Verdict: the proof is correct; three sentences of the claim needed repair.** Read line by line.

- **Step 1:** the constants are right, also by a script for `d = 2` to `6` and `L < 400`.
- **Step 4:** the ergodicity is right. `A` preserves both cosets and acts on their independent labels with infinite orbits.
- **Step 5:** the use of the theorem of Lyons and Schramm is right. The property depends only on the cluster and is invariant. The reader went through their pivotal lemma and the argument with the walk for sites in outline, and they carry over.
- **Step 6:** the bound on the density is right.

Repairs in the claim, all made: in the second item of Theorem 2, `S'` was defined only for `A = Z^d`; the sentence after Corollary 4 on the "rigorous range of possible profiles" was not proved; in (D2) the whole group is an admissible fibre. Three additions to the proof page were made as proposed (density in Corollary 3, the constant in Corollary 4, the exact quotation in Step 5). A fourth proposal, to cite Ivanov (arXiv:math/0210191) directly in (D2), was not followed: `fpbs-burnside-embedding-input` states what is used, and we have not read that paper.
