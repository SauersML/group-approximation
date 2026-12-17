# Borsuk's question on homotopy domination: guide to the Lean files

K. Borsuk (*Theory of Retracts*, 1967, Ch. IX, Problem (12.7)), as quoted by D. Kołodziejczyk (arXiv:1411.1032, p. 1), asks whether two ANRs that homotopy dominate each other have the same homotopy type. We have not seen the book. The written proof that the answer is no, for finite complexes of dimension two, is `research/mutual-domination-without-homotopy-equivalence-dim-2.md`. A formal proof that two such polyhedra exist, also in dimension two, and so that the answer is no, is in the library, in `GroupApproximation/HomotopyDomination`. The formal proof goes another way than the written one: the maps are given on loops and discs, and no homology is used.

Namespace `GroupApproximation.HomotopyDomination`:

- `Statement`: the question for compact ANRs, and the answer as a statement on finite simplicial complexes in `ℝⁿ`. It proves nothing.
- `Kill`: if letters `h_i` satisfy the relators `Q_i` and `R_k` and commute with some words, the complex of the presentation dominates the complex without these letters, with more spheres.
- `Groups`: for a finitely presented group `G` isomorphic to `G × G`, a presentation of `U(G) × G` and, by adding the letters `h_i` once more, a presentation of `U(G × G)`, where `U(G) = (G ∗ ℤ) ⋊ G`.
- `Assembly`: two finite presentations whose complexes dominate each other and whose groups are not isomorphic.
- `Invariance`: presentations with homotopy equivalent complexes have isomorphic groups.
- `FinitePolyhedron`: finite simplicial complexes in a normed space are compact ANRs in the sense of `Statement`, so `PolyhedraAnswer` implies that the answer to `BorsukQuestion` is no.
- `Geometric`: the realization used here is homeomorphic to the space of a finite `Geometry.SimplicialComplex` in some `ℝⁿ`.
- `Answer`: the two final statements, `polyhedraAnswer` and `not_borsukQuestion`.

Dimension two:

- `StatementDimTwo`: the statement; every simplex has at most three corners.
- `Segments`, `Cells`: the complex of a finite presentation, cut into simplices with at most four corners.
- `Nerve`: a union of closed convex sets is homotopy equivalent to the complex of given corners.
- `Collapse`: tetrahedra with a free side are pushed in from there.
- `DimTwo`: the complex of a finite presentation is homotopy equivalent to a finite simplicial complex of dimension at most two.
- `GeometricDim`: its polyhedron in `ℝⁿ` has the same dimension.
- `AnswerDimTwo`: the final statement, `polyhedraAnswerDimTwo`.

These sixteen files compile, without `sorry`. The final statements use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and no published theorem is assumed as a hypothesis.

The statements do not say which fundamental groups the polyhedra have. That is in the written proof only.

The files import `GroupApproximation.HopfDegreeOne` and `GroupApproximation.MutualRetracts`.

That there are two finitely presented groups that are retracts of each other and not isomorphic was shown before us, on the site Left to Solve. A pair of groups was given there on 30 November 2026 ([pull request 160971](https://github.com/lefttosolve2/open-math-agents/pull/160971)), with two steps argued from published theorems and not proved in Lean; a complete Lean proof followed on 8 December ([pull request 227438](https://github.com/lefttosolve2/open-math-agents/pull/227438)). See [the claim page](../research/mutual-domination-without-homotopy-equivalence.md) for all credits.
