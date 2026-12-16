VERDICT: correct
REVIEWER: cite-oa-3-reader-7
PROVER: cite-oa-3
Page read: 2026-12-16 14:19 (local time of the Mac), second reading; the first was at 14:12

Changed since the first reading: the title now says "randomized", equal rank, questions for rank values, and only the rank in binary. New are the sentence on the earlier paper about tables and the sentence on 1/e.

Compared: the introduction with the main theorem and the history part, references.bib, lean/docs/114.md, the entry of family 114 in CONTENTS.md, the introduction of the earlier paper on tables; for the sentence on 1/e also the section build/sections/counting.tex.

Right:
- Definition of the two functions, equal total rank, the set counted, weight one per vector: as in the paper.
- Theorem: one algorithm, rational e, f in (0,1), relative error e with probability at least 1 - f, output 0 when Z = 0, bound in every run by one polynomial in n, the input length, 1/e and log(1/f), oracle work itself not counted: as in the paper.
- "Tables": checked by hand. x(A) <= r_1(A) for A = one row gives x(row) <= its sum; as the total is R, all are equalities; the other direction is clear. The same for columns.
- "For tables this was already in an earlier paper of OpenAI, also with bounds on the entries": right ("An FPRAS for Cell-Bounded Contingency Tables", 24 September 2026; both dimensions variable, binary input, randomized).
- "Its time grows with 1/e itself": right for the algorithm of the paper; its parameters are polynomials in a number N that contains 1/e rounded up as a summand.
- Lean 114: two matroids of equal rank, independence oracles, from the paper of 23 September 2026. As the page says.
- Credits: N. Anari, K. Liu, S. Oveis Gharan, C. Vinzant; the factor 2^(O(R)); M. Dyer, R. Kannan, J. Mount; M. Cryan, Dyer. Initials agree with references.bib.

Better, but not false:
- The proof builds on the two earlier papers (two matroids; tables). The page names both, but not as inputs of this proof.

Not checked: the proof.
Weakest point: that the proof depends on two unrefereed papers of the same source is not said.
