VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: title, Statement, history, quotation and Lean remark with Section 1, Section 1.1 and Theorem 1.1 of the paper and with the scope page 108.
1. Title: exactly the theorem; it does not say that c is an absolute constant (repair 13, optional).
2. Statement: right (complex numbers, affine-linear entries, limit of the coefficients at fixed size n, m >= 1408, c = 1/(5529600 e)). The last sentence follows, since an exact representation is a constant sequence.
3. Credits: Mignon and Ressayre, Landsberg, Manivel and Ressayre, and Grenet are in the paper with the bounds m^2/2, m^2/2 and 2^m - 1.
4. The remark on branching programs is the paper's own consequence, for vertices and for edges.
5. What it leaves open: the paper says that a superpolynomial bound remains open, exact and in the limit. This was so on 24 September 2026; OpenAI's paper of 24 November 2026 on circuits for the Hamiltonian cycle and the permanent gives one. Second look: the paragraph "A later theorem" agrees with Theorem 1.1 of that paper (absolute c, threshold depending only on the characteristic, characteristic different from 2, only the coefficients of degree m approximated). The last sentence of the page is right too, since that paper carries its bound over to the size of determinants. Its Lean page 379 has only a weaker form (more than m^C gates for each fixed C, exact circuits); our page makes no Lean remark on it.
6. Lean: right; the bound for exact representations and for limits, without the consequence for branching programs. The route does not claim the latter.
Not checked: the proof in the paper.
Repairs asked for: 13 (optional).
Weakest point: none that matters.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
