VERDICT: correct
REVIEWER: cite-oa-3-reader-3
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:30:28.
- Compared with the main theorem and "Historical context" in the introduction. Exact: total functions, error 1/3, (1 + Q)^4, the family for every k >= 2 with m a large power of 4, constants depending on k. The page says which half was known (Aaronson, Ben-David, Kothari, Rao and Tal, 2021) and which is new.
- Lean: CONTENTS.md, family 284, has no Lean link. The route is right.
- Checked by hand: (2 - 1/k)/(1/2) = 4 - 2/k. For given e > 0 take k > 2/e; the powers of log m do not matter for large m, so R is larger than Q^(4 - e). For k = 3 the exponent is 10/3, more than 3, so R = O(Q^3) is false. Right. The paper says the same on the conjecture.
- "For functions defined on a part of the inputs the gain can be exponential": the paper speaks of it as known.
- Credits agree with the paper.
- Not checked: the proof.
- Weakest point: none of weight.
