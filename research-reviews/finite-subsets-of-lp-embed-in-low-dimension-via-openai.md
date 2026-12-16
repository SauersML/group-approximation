VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, quotation and Lean remark with Sections 1 and 1.1 and Theorem 1.1 of the paper and with the scope page 094.
1. Title: exactly the paper's abstract; p = 2 is covered there by the lemma of Johnson and Lindenstrauss.
2. Statement: right (γ in both ranges, constant depending on p and D, both bounds for D = 1; the upper one holds for all n, the lower one for n >= 9).
3. Credits: Johnson and Lindenstrauss, Schechtman (below 2, from n log n to n), Naor and Ren, Brinkman and Charikar are in the paper. The words "strong lower bounds" are not: the paper only says "obstruction". Repair 10.
4. Our consequence for balls: proved. With m generators |B| <= (2m + 1)^r = exp(c r) for r >= 1. The theorem with D = 2 for the image of B gives d <= exp(C (c r)^γ), so C' = C c^γ depends on p and c only. The distortions multiply to 2 D_0. If B has one point there is nothing to show. The Statement's condition p ≠ 2 is in force here.
5. Lean: right, all bounds of Theorem 1.1.
Not checked: the proof in the paper; the cited papers of others.
Repairs asked for: 10 (needed), 11 (optional: the lower bound is for some sets of n points, not for each).
Weakest point: the sentence on p = 1.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
