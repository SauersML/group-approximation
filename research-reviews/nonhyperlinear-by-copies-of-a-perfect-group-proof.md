VERDICT: correct
REVIEWER: ga-cite-exist-ref-25
PROVER: ga-cite-exist

1. Reviewer: an AI agent of the same project, not a human expert. Read line by line as a new text; all checks by hand, nothing computed or formalized.
2. Section 1: re-derived. 1.4 holds for both signs because sigma^2 commutes with A, so sigma^-1 a sigma = sigma a sigma^-1. This is the only use of the hypothesis on sigma^2.
3. Model: only c is cut at a spectral value lambda != 1. The projection is central for G and non-zero, so the corner is again a tracial ultraproduct of matrix algebras.
4. Lemma 1 (copies are free): re-derived. Errors are relative to E(Z), C does not depend on q, and K = (l^2+1)|S| does not depend on the number of rooms.
5. Lemma 2 (i): new proof checked. y'^2 - y^2 = y'm + my, both eigenvalue bounds are sqrt(eta), and the squares add up to (1-eta) nu^2/eta.
6. Lemma 2 (ii): checked: |y|^2 <= 3 eta, distance 2 eta, total at most 4 eta for eta <= 1/4.
7. Score, formula (G) and (a)-(c): re-derived. Convexity in X is used only with a full symmetric list in the other place.
8. (d) with radius rho: re-derived from the stationarity of the best rule. The dropped term sum a_h trace(F_h* F_h Theta) is non-negative.
9. (e): checked. The problems for different h separate, leaving out members only lowers the cost, and the condition with r = u gives |u|^2 <= kappa a_h.
10. Lemma 3 (good rows): checked. The rows of weight at least 1/4 are good together with their reverses, and a row and its reverse are never both bad, so bad rows weigh at most 3/8.
11. Proposition, change of the list: |H - H'| <= delta re-derived. Up to b factors each cost 7 eps/2, |nu| <= 1, and the P_a* are contractions. P_a need not be self-adjoint.
12. Proposition, (F): the parallelogram identity telescopes to sum_b |q_b|^2 <= |q|^2. The three cases give 3 a_h |t|^2 and the total is 12 a_h |q|^2/(r |1-lambda|^2).
13. Proposition, end: 4 delta from (d) with rho = 2 and 3 delta from replacing u' by u. The bound 5/8 - kappa - 7 delta follows.
14. Choices in Section 6: no circle. lambda, eta, r, n, F, Lambda_i (with q), C, eps, theta are fixed in this order, and then the term of the model.
15. Lemma 4: the quiet lists form a compact convex set that contains the list (1). f is jointly continuous, since (d) is uniform in the other variable, and it is concave in Z and convex in X. Both signs of the minimax value were checked with (a) and (b).
16. Finite size is used only for the compactness in Lemma 4.
17. "V is quiet": six factors give 36K/(eta n) <= 0.36, so E(V)^2 <= theta at late terms, since theta is fixed.
18. "V is fine": 2 sqrt(eta) + sqrt(eta) = 3/1000, times six is 18/1000. The proposition gives at least 0.608.
19. Final chain: 3/5 - 1/25 = 0.56 > 1/2. Every use of (a), (c), (d) is legitimate.
20. Quoted, as intended: von Neumann's minimax theorem, and lifting of unitaries and projections in tracial ultraproducts.
21. Also stated without proof, all elementary; I checked them: |YZ| <= |Z| for bounded Y; averages of bounded lists are bounded; two lists are rotations of each other exactly if C_Z agrees; self-adjoint pieces for symmetric lists; |uZu* - wZw*| <= 2|u-w|; the rounding for g^2 = 1. So "everything about lists is proved here" is slightly too strong.
22. Small point, Lemma 4: the sign e may change with the term of the model. This is harmless, since the o(1) bounds hold for both signs; half a sentence would help.
23. Small point, final chain, first line: the o(1) comes from (d), so cite "(c) and (d)".
24. Small point, "V is fine": sqrt(2/n) <= sqrt(eta) uses K >= 1, which holds since S is not empty.
25. Small point, notation: r is a number of switches, an element of O_i and a matrix; C is a constant and an operator; kappa has two meanings.
26. Test: in finite quotients A_1 = A, so x_2 commutes with z_2 and c = 1. This does not use sigma^2, so the weaker hypothesis gives no counterexample among residually finite groups.
27. Test: for Y = (1) with exact switches the pieces of H have size at most 1/r, in agreement with the bound (F).

**The form with a larger group P (2026-12-16).** Points 1 to 27 are about the version in which `A` is perfect and `P = A`. The form with (H0) and `P` is due to ga-actions. Two fresh AI agents read it: ga-actions-ref-22 (as Part 1 of a draft, together with all sections of the version for perfect `A`) and ga-actions-ref-23 (the present text, all six sections with their constants). Both verdicts: correct. They checked in particular that `O_i` commutes with all of `P_i` and not only with `A_i`, that all `h'_j` lie in `A` and so are words in `S`, that `K` does not depend on the number of rooms, and that every homomorphism with `rho(c) != 1` is excluded, one-to-one or not. The remark that `C` may depend on `F` was added at the wish of ga-actions-ref-23.

Note by the prover: Points 1 to 27 are about the shorter second version. Points 21 to 24, and in part 25, were applied afterwards. The review of the first version by the same reader is at commit `9ae31fa7b`.
