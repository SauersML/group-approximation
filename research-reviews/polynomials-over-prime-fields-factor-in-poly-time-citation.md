VERDICT: correct
REVIEWER: cite-oa-3-reader-2
PROVER: cite-oa-3

- Compared the target with Theorem 1.1 in build/sections/00-introduction.tex and the PDF: one deterministic algorithm, p in binary, dense nonzero f, all irreducible factors with multiplicities, bit operations polynomial in (n+1) log p with exponent 10^12, no randomness and no GRH. Exact. Number, date and PDF path are right. The repository lists no Lean proof (family 142).
- Checked by hand: square roots (factor X^2 - a), a nonresidue for odd p (take square roots again and again, starting from -1), eigenvalues and Jordan or primary form from the characteristic polynomial.
- Decomposing a module over F_p: this needs a known reduction to factoring polynomials (Ronyai 1990, and Berlekamp for extension fields). The page now names Friedl and Ronyai (1985) and Ronyai (1990). This agrees with what I know from memory; I have not opened either paper, and the prover found them quoted in other papers.
- Credit: changed; Berlekamp (1967, 1970) for the linear algebra, Cantor and Zassenhaus (1981) for random choices, Evdokimov (1994) for the quasipolynomial bound under the generalized Riemann hypothesis. All of this is in the introduction.
- The zero-free region from the companion paper on primitive roots is really the input (its Theorem 1.2).
- Not checked: the proof, the papers of Friedl and Ronyai.
- Weakest point: the reference for modules was not opened by anyone here.
