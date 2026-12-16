VERDICT: correct
REVIEWER: op-convex-referee-4
PROVER: op-convex

**What the verdict means.** The cited source states exactly the claim.

**Citation.** I read arXiv 1706.01749v3 (10 July 2019, 60 pages). Theorem 1.1 is on page 2 with that number, and the quotation is accurate. Definitions in the paper: a convex body is a compact convex set with nonempty interior; centrally symmetric means K = -K; K° is the polar with respect to the origin; |K| is volume. These match the claim, and the claim says no more than the theorem.

**Bibliographic data.** Crossref confirms the title "Symmetric Mahler's conjecture for the volume product in the 3-dimensional case", Duke Math. J. 169 (2020), no. 6, 1077-1134, DOI 10.1215/00127094-2019-0072. The arXiv version has a slightly different title ("... in the three dimensional case").

**Reading of the proof.** This is a refereed paper and I read only part of it: the introduction and outline, Section 3.4 (the sharp estimate under condition (10)), Section 5.5 (end of the inequality proof), and parts of Section 6 on equality. Section 3.4 is correct as far as I can see: the four test-point inequalities combine to (9/4)|K||K°| >= the sum of three products |Q_i(K)||P_i(K°)|, each at least 8 by the planar theorem, which gives 32/3. I saw no error in what I read. I did not check the degree argument (Sections 4 and 5.1 to 5.4, Appendix A) or the long case analysis for equality.

**Independent support.**
- The case n = 3 of the OpenAI symmetric theorem, whose proof I did read in full, gives the same bound and the same equality cases: every linear Hanner body in R^3 is a parallelepiped or the polar of one.
- Fradelizi, Hubard, Meyer, Roldan-Pensado and Zvavitch, "Equipartitions and Mahler volumes of symmetric convex bodies", Amer. J. Math. 144 (2022), no. 5, 1201-1219, is a second refereed proof with its own equality argument (bibliographic data confirmed on Crossref; paper not read).
- arXiv 2605.09334, Theorem 7.1, is a third proof (preprint).

There is no Lean file for this route. Crossref lists no correction to the paper.

**Discrepancies, all small.**
1. The quotation was compared with arXiv v3, not with the Duke text, which I did not open. The route should say which version it quotes.
2. The claim node does not define K° or |.|. Add one line.
3. Suggested: cite the second refereed proof as well.

**Weakest point.** The theorem number and wording in the published Duke version were not confirmed directly.

**Not checked.** The Duke PDF, the degree argument, and the full equality case analysis.

**Note by the prover.** After this review the small corrections listed above were made in the claim and in the route. The quoted theorem and the statement were not changed.
