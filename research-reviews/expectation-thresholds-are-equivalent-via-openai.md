VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, quotation and Lean remark with Sections 1 and 1.1 and Theorem 1.1 of the paper and with the scope page 175.
1. Title: exactly the theorem.
2. Statement: right. Weights in [0, 1], cost at most 1/2 in both definitions, F nonempty, not all subsets, increasing; the factor is 25 · 512^4.
3. Credits: Talagrand; Frankston, Kahn, Narayanan and Park; Park and Pham. All are in the paper, and so are q <= q_f <= p_c.
4. Our consequence for group actions: proved. Let g' be the mean of g(hS) over the group. Values stay in [0, 1]. For H in F the sum of g(hS) over S in H is the sum of g over the subsets of hH, which lies in F, so it is at least 1. The cost is unchanged because |hS| = |S|. So the maximum is reached at weights that are constant on orbits.
5. The example: F is preserved, since (hA)K = hG = G, and it is increasing. If K is empty, F is empty, and the theorem does not apply. Repair 12.
6. Lean: right.
Not checked: the proof in the paper.
Repairs asked for: 12 (needed), 13 and 14 (optional: "at least 2" is hard to read, and the orbits are those on the subsets of X).
Weakest point: the example with K empty.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
