VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Second reading, of the page as changed on 2026-12-16 13:17. The first verdict was "wrong"; all its points are repaired.
- Compared the target with Theorem 1.1 and Corollary 1.2 in build/intro.tex and the PDF: exponent 9/4 over every field, and at least n^(9/4)/2 nonscalar multiplication or division gates for n >= 2. Exact and unconditional.
- The first consequence now claims the lower bound only for inverse and determinant (Strassen; Baur and Strassen), and only the upper bound for rank and for one linear system. That is what is known.
- Lean: lean/docs/379.md covers the exponent and says that the gate bound for each n is not formalized. The route now says both.
- Credit now names Amanov, van den Berg and Zuiddam, and Lu, as the introduction does.
- Not checked: the proof, the Lean files. That the case of one linear system is open was read only in search extracts of arXiv 2106.08090 and 2106.13210.
- Weakest point: that last statement rests on extracts, not on the full papers.
