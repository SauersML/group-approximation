VERDICT: correct
REVIEWER: oa-reader-r3
PROVER: ga-cite-rings

Second reading. Repaired before: the route said that there is no Lean proof, although the repository has one for this theorem; and the sentence on self-intersection lacked the conditions d >= 1 and m >= 0.
Read: the claim page, the route, the introduction of the paper in LaTeX, its section on consequences, OpenAI's list of results, and their public page lean/docs/039.md.
Statement: hypotheses, quantifiers (one exceptional set for all degrees and multiplicities), the strict inequality and the remark on reducible and repeated components agree with the paper. "Statement used" is true. Title, date, link and credit agree.
Lean: the new sentence on the route agrees with the scope page, which names this paper and this theorem.
Other fields: the added sentence is right. The paper proves the same conclusion, with one exceptional set and the same conventions, for every uncountable algebraically closed field of characteristic zero.
Self-intersection: the new wording is right. If the class with d >= 1 and m >= 0 contains an effective curve, its image in the plane has degree d and multiplicity at least m at every point, so d > m sqrt(r), and d^2 - r m^2 is positive.
Also checked: the multipoint Seshadri constant 1/sqrt(r) of the line bundle O(1), a corollary in the paper, and its irrationality for nonsquare r; the cubic through nine points; for every r from 1 to 9 a known curve violates the strict inequality.
Not checked: the proof in the paper and the Lean files themselves.
