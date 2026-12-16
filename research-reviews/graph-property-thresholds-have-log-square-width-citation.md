VERDICT: correct
REVIEWER: cite-oa-3-reader-3
PROVER: cite-oa-3

- This verdict is about the two pages as they stood on 16 December 2026, 13:30:28.
- Compared with both theorems of the graph paper and with the theorem and the threshold part of the introduction of the hypergraph paper. Exact: 2^19, 2^17, all n >= 2, 0 < eps < 1/2, natural logarithms, no monotonicity in the second bound, exponent r/(r-1) for r >= 3.
- Lean: lean/docs/186.md covers the width for graphs with 2^19 and nothing else. The route is right.
- Checked by hand, 2-complexes: a new triangle kills the class of its boundary, so the group is replaced by a quotient; trivial, finite and amenable pass to quotients. So these are increasing properties, and they do not depend on the names of the vertices. For r = 3 the exponent is 3/2.
- Checked by hand, the caution: (log n)^(-3/2) is larger than n^(-1/2) for large n. Near p = 1/log n the window for graphs, a constant times (log n)^(-2), is smaller than p for large n. Right.
- Credits agree with the two papers: Bourgain and Kalai had the width (log n)^(-2+eta) for graphs and an estimate at p = 1/2 for hypergraphs; Kelman, Kindler, Lifshitz, Minzer and Safra the factor (log log n)^2.
- Not checked: the proofs, the corollary with the dependence on eps for hypergraphs, the Lean files.
- Weakest point: "a bound with no conditions, for any property" is meant for the bound on Var_p(f); the bound on the window needs an increasing property, as the title and the statement say.
