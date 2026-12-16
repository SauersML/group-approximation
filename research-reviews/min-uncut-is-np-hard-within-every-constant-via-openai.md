VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, quotation and Lean remark with Section 1 and Theorem 1.1 of the paper and with the scope page 102.
1. Title: the abstract's statement, in terms of edge deletion; the paper shows that this is the same number.
2. Statement: right (K >= 2, simple undirected unweighted graph, integer k >= 1, strict inequality in the second case).
3. Credits: the algorithm, 1.48969 (Martinsson), the two steps before it and the conditional result are in the paper. All these hardness results are for weighted graphs; the page can be read as if this were so for the first ones only (repair 6, optional).
4. Our consequence, line by line: every function on the vertices with values in Z/2 is the indicator function of a set S, and its coboundary is 1 exactly on the edges between S and its complement. So the cochain that is 1 on every edge differs from it exactly on the uncut edges, and the distance to all coboundaries is the least number of uncut edges. A method for all 1-cochains would work for this one. Proved.
5. What it leaves open: really open; the paper has every constant from below and O(√(log |V|)) from above, and says nothing on what lies between. Lean: right.
Not checked: the proof in the paper.
Repairs asked for: 6 (optional).
Weakest point: none that matters.

Second look: repair 6 is in. The new sentence on the starting point is right; Section 1.2 names Håstad's parity gap and the repetition theorems of Raz and Holenstein, and says that neither step assumes unique games.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
