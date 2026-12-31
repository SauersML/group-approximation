# A determinant inequality for the Cayley hyperbolic plane

## Statement (`CayleyPlaneDeterminant/Challenge.lean`)

For a probability measure `μ` and unit tangent vectors `w θ` of the Cayley hyperbolic plane (that
is, of `𝕆² = ℝ¹⁶`) let `H` be the average of the orthogonal projections to the real lines `ℝ w θ`,
and `Ĥ` the average of the orthogonal projections to their Cayley lines. Then
`det H ≤ det ((Ĥ - H)/7)`.

This is inequality (15) of Yuping Ruan, *The Cayley hyperbolic space and volume entropy rigidity*,
arXiv:2203.14418v1 (28 March 2022), page 12. For the complex and quaternionic hyperbolic spaces the
analogous inequality is due to G. Besson, G. Courtois and S. Gallot, as the paper explains. For the
Cayley plane the paper says: "Recall that it is not clear whether (15) holds in the Cayley
hyperbolic setting."

It also follows from a theorem of S. Nayak, *The Hadamard determinant inequality - extensions to
operators on a Hilbert space*, J. Funct. Anal. 274 (2018) (arXiv:1704.05421, Corollary 4.16): a
positive linear map that preserves the identity and the trace does not lower the determinant.

## The Lean proof

* **Main theorems.** `CayleyPlaneDeterminant.det_lineAverage_le`
  (`CayleyPlaneDeterminant/Solution.lean`).

The route (`DESIGN.md`). The projection onto the Cayley line of a unit vector `(a, b)` is
`x ↦ (|a|² x₁ + x₂ (b* a), x₁ (a* b) + |b|² x₂)` (`Octonion.lean`). So it is quadratic in `(a, b)`,
and `Ĥ = L H` for a linear map `L` of operators. The map `T A = (L A - A)/7` takes rank one
projections to positive operators, fixes the identity and preserves the trace. So in eigenbases of
`H` and `T H` the eigenvalues of `T H` are the images of those of `H` under a doubly stochastic
matrix, and the inequality follows from the inequality of the arithmetic and geometric means
(`Proof.lean`).

Only the inequality for tangent vectors is formalized: the Cayley hyperbolic plane, its metric and
its Busemann functions are not. See the docstring of `Challenge.lean`.

Text and code by AI agents, directed by Sauers. No human expert has reviewed this work.
Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
