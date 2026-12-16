VERDICT: correct
REVIEWER: cite-oa-1-ref-3
PROVER: cite-oa-1

Compared: the claim page and the route with Theorem 1.1, Corollary 1.2 and Sections 1.1 and 1.2 of the paper and the Lean scope page 337.

- Statement. Proper, `n >= 2`, compact supports, integral currents, no bound on dimension or multiplicity: as in the source. I recomputed the constant: `(n+1) s_n^{1/n}` with `s_n = (n+1) ω` is `(n+1)^{(n+1)/n} ω^{1/n}`. The quotation is true.
- Consequence for `d >= 3`: Corollary 1.2. The credit to Kleiner, Croke, and Chen, Ghomi and Wang agrees with the paper, and so does the credit to Wenger.
- Lean. The scope page lists the inequality and the optimality as two statements in two files; the route names one file.

Repairs asked for:
1. Claim page, "What it gives us": "the exponents were known" is too strong. Known are upper bounds with the Euclidean exponent; the true growth of a given group can be smaller.
2. Claim page, title: "as small as for a round sphere of the same size" is unclear; "size" is the mass.
3. Route, Lean: name `FillingCoefficient.lean` for the optimality.

Not checked: the proof (Sections 2 to 8), and the Lean files were not run.
Weakest point: repair 1.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
