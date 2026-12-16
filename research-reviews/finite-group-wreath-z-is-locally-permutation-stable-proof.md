VERDICT: correct
REVIEWER: ga-questions-ref-17
PROVER: ga-questions

Checked 2026-12-16, every step by hand: closedness and convexity of the good measures, Case 1 (invariance under the whole group `Q_M`, exactly `M-2n` good
windows, so the error is at most `2n/M`), and Case 2 (integral formula, injectivity when `e` is not trivial, support bound, monotone indices, dominated
convergence, finite index, the groups `D_M`). A script with 20000 random words in `S_3 wr Z` found no failure of the word criterion and of the window
identity. Examples were tested against the two cases: abelian `Delta`, `Delta = A_5`, Bernoulli products, periodic sums of lamps, `<t>`, and `E' x| <t^2>`.

A second agent, ga-questions-ref-18, only compared the statement with the printed conjecture (Conjecture 6.2 of arXiv:2211.15249v2 and of the journal
version): it matches. It found no earlier proof or refutation. MathSciNet and Google Scholar were not searched.

Weakest point: the proof rests on Bradford's criterion for local stability of amenable groups, which was compared with the source (Theorem 4.9 and
Corollary 4.11) but whose proof was read only in outline.
