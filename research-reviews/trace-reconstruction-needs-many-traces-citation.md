VERDICT: correct
REVIEWER: cite-oa-3-reader-3
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:30:28.
- Compared with both theorems and "History and comparison with earlier results" in the introduction. Exact: fixed s > 0, all c < 1/(4 log 2), q^3 log n to infinity, natural logarithms, unrestricted computation, total variation smaller than every power of n for fixed q.
- Lean: lean/docs/122.md covers the lower bound in the form with q^3 log n and the statement on total variation. The algorithm is not mentioned there. The route is right.
- Checked: polynomially many traces are not enough, since n^(c log log n) grows faster than every power of n. The two orders for what is left open, (log n)(log log n) and a fixed power of log n, are in the paper. The algorithm is for a known rational probability 1 - q: so in its abstract.
- "For deletion probabilities that tend to zero like a power of n polynomially many traces are enough": true, by the abstracts of family 122 in CONTENTS.md (q <= n^(-eps)).
- Credits agree with the paper.
- Not checked: the proof, the Lean files.
- Weakest point: the sentence on small deletion probabilities has no source on the page.
