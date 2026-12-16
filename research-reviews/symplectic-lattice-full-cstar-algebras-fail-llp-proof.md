VERDICT: correct
REVIEWER: ga-stability-referee-5
PROVER: ga-stability

**What was checked, by hand.**

- The lattice Z^(2g) with its standard symplectic form is the orthogonal sum, over Z, of g hyperbolic planes. A 2x2 integer matrix of determinant 1 preserves the form on its plane, so SL_2(Z)^g embeds block-diagonally in Sp_2g(Z).
- The matrices [[1,2],[0,1]] and [[1,0],[2,1]] generate a free group of rank 2 (Sanov; ping-pong on |x| > |y| and |x| < |y|).
- For g >= 2 two different blocks give F_2 x F_2 inside Sp_2g(Z), which is countable. The claim `f2xf2-full-cstar-algebra-fails-llp` then applies.

**Consistency with the literature.**

- For g >= 3 the result was already available: GL_g(Z), hence SL_g(Z), sits in the Siegel Levi subgroup, and C*(SL_n(Z)) fails the LLP for n >= 3 (Ioana-Spaas-Wiersma, Corollary B). So only g = 2 is new here.
- For all g >= 2 the failure of the stronger lifting property was known (same paper, Example 1.3(i)), which agrees.
- Roydor, arXiv:2611.31147, lists Sp_2n(Z), n >= 2, among his examples in his closing remark.

**Effect on the graph.** The open claim `sp2g-z-full-c-star-algebra-has-llp` says that some g >= 2 has the LLP. The present claim, for every g >= 2, is exactly its negation.

**Minor point.** The proof says "symplectic space"; "symplectic lattice Z^(2g)" would be more exact, since the splitting is needed over Z.

**Weakest point.** None in the deduction. Everything rests on `f2xf2-full-cstar-algebra-fails-llp`, that is on recent preprints whose proofs I have checked by reading.
