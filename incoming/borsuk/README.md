# Borsuk's question on homotopy domination

Not built yet, nothing here is a claim.

K. Borsuk (*Theory of Retracts*, 1967, Ch. IX, Problem (12.7)), as quoted by D. Kołodziejczyk (arXiv:1411.1032, p. 1), asks whether two ANRs that homotopy dominate each other have the same homotopy type. We have not seen the book. The written proof that the answer is no, for finite complexes of dimension two, is `research/mutual-domination-without-homotopy-equivalence-dim-2.md`. The files in this folder are a draft of a formal proof.

Namespace `GroupApproximation.HomotopyDomination`:

- `Statement`: the question for compact ANRs, and the answer as a statement on finite simplicial complexes in `ℝⁿ`. It proves nothing.
- `Kill`: if letters `h_i` satisfy the relators `Q_i` and `R_k` and commute with some words, the complex of the presentation dominates the complex without these letters, with more spheres.
- `Groups`: for a finitely presented group `G` isomorphic to `G × G`, a presentation of `U(G) × G` and, by adding the letters `h_i` once more, a presentation of `U(G × G)`, where `U(G) = (G ∗ ℤ) ⋊ G`.
- `Assembly`: two finite presentations whose complexes dominate each other and whose groups are not isomorphic.
- `Invariance`: presentations with homotopy equivalent complexes have isomorphic groups.
- `FinitePolyhedron`: finite polyhedra are compact ANRs in the sense of `Statement`.
- `Geometric`: finite complexes are homeomorphic to finite `Geometry.SimplicialComplex`es in `ℝⁿ`.
- `Answer`: the two final statements, `polyhedraAnswer` and `not_borsukQuestion`.

All parts are written and none has been compiled. No published theorem is assumed as a hypothesis.

The files import `GroupApproximation.HopfDegreeOne` and `GroupApproximation.MutualRetracts`. Both are written and not on main, so this folder cannot be built yet.

That there are two finitely presented groups that are retracts of each other and not isomorphic was shown before us; see `research/mutual-domination-without-homotopy-equivalence.md` for the credits.
