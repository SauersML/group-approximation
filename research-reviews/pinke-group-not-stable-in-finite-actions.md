VERDICT: correct
REVIEWER: ga-questions-ref-19
PROVER: ga-questions

Checked 2026-12-16 against the source of arXiv:2610.35841 and against Definition 3.7 and Question 3.12 of arXiv:2403.09582. The definition of stability in finite actions is
the same, for finitely presented groups, and the question asks for any residually finite group. The retelling of the proof is correct: `q(t)` normalizes `q(H)`, so `q(H) = q(N)`; the
constant `4C` is right and the inequality passes to metric ultraproducts. By hand, and by script for `n = 1, 2, 3`: `H` acts, the relation of the HNN extension fails in one layer only,
`E_n` is invariant under `H`, and the half translation changes the digit exactly when `i < n` and `l_1` is odd, a proportion `n/(2(n+1))` of the points.

Weakest point: the attribution of single steps, which was corrected to what the paper says. The paper is a preprint that was not refereed elsewhere as far as we know.
