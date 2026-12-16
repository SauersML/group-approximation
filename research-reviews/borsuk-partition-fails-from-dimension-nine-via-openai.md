VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: Theorem 1.1, "History and the method", Lemma 2.1 and Corollary 7.1 with its proof in papers/129.txt; papers/lean-156.md. The set, the nine-dimensional space, the norm, the diameter, "ten sets" and "every `d >= 9`" agree with the source. The
history (1933; Kahn and Kalai; 64 by Jenrich and Brouwer; 63 by a public note of Grinsztajn) agrees. The quotation, dates, numbers, link and Lean remark agree; the Lean page speaks of dimension nine only.

Our own statement on closed sets, line by line. The formula `||u u^T - v v^T||^2 = 2 - 2 (u·v)^2` is (2.1) of the paper; it is largest exactly when `u·v = 0`. A closed set `C` of lines is compact in projective space. If it has no two orthogonal lines, the
continuous function `(u·v)^2` is positive on the compact set `C x C`, so it has a positive minimum there, and the diameter of `C` is less than `sqrt(2)` (the empty set is harmless). Ten such sets would cover `X`, against Theorem 1.1. Correct, and "closed" is really used.

`X` is one orbit of `O(4)` under conjugation: correct.

"What it leaves open": dimensions 4 to 8. The paper says that it does not determine the smallest dimension; that dimension three is settled is well known, and so are one and two.

Repairs asked for: none.
Not checked: the proof of Theorem 1.1 (Corollary 7.1 was read and is short and clear).
Weakest point: none found.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
