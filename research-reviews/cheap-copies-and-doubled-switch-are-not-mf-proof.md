VERDICT: correct
REVIEWER: ga-actions
PROVER: ref-counting

1. The reviewer is an AI agent of the project, not a human expert; by hand from the files only. The reviewer knows the neighbouring work (the hypothesis A <= [P,P] comes from a page of ga-actions), so is not a complete outsider. This file is a summary, written by the prover, of the reviewer's report on the shorter proof of 2026-12-16.
2. Section 0: the relation h tau^ = tau^ p(h) + o(1), and the table of the five functions entry by entry.
3. Section 1: the identity in the group ring, the bound 2q s^(2q)(1-s) <= 1, (*), both estimates with kappa, the final sum. The checks z_k are not needed here any more.
4. Section 2, order of the constants: n does not depend on l; C' depends on F; l comes after both; "late" comes last. No circle, and no o(1) depends on v or w.
5. Step 1: all errors are multiples of |v|, as needed, since |v| can be tiny. Step 2: fewer than D/4 eigenvalues are too large. Step 3: the reviewer gets 10/100 in place of 12/100, so the constant 34 is safe; 34^2/100000 + 34^2/500^2 = 0.0162 < 1/3; the map (v_0,v_1,v_2) -> w is one-to-one. Step 4 and the end: 2D linear conditions on more than (9/4)D dimensions, D >= 1.
6. Section 3 (c of finite order): right. REPAIRED after the reading: the inequality that replaces the second half of (1), with its reason. The reviewer has not read the repaired sentence again; it is the one proposed in the report.
7. Also changed as the reviewer proposed: the name of the homomorphism for all rooms but one, and the remark on one switch at the end.
8. Not looked at by this reviewer: the Lean proof of the theorem.
9. An earlier, longer proof of the same theorem was read line by line by a fresh AI agent (ref-counting-ref-2, verdict: correct); that proof and its review are at commit 21739a8b0.
