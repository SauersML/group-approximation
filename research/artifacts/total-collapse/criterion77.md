# A cut criterion for straightening an isomorphism of binary shift rings

Research note, 15 December 2026. This is a conditional rigidity theorem. The unconditional flip-conjugacy question remains open here. See `baire77-review.md` for the basis and dynamical arguments, `cut77-review.md` for the local algebra and failed trace approach, and `audit77-review.md` for the shorter global proof and corrections. The separate exploratory `support77-review.md` concerns an obstruction on a ray, not a counterexample to the question.

Let X and Y be infinite minimal two-sided subshifts, with shifts T and S. Write R_X for the algebraic crossed product of the locally constant binary functions D_X by the integers, and similarly on Y. Fix an isomorphism φ:R_X→R_Y. At y the target acts on the finitely supported binary sequences with fδ_i=f(S^i y)δ_i and the shift sending δ_i to δ_{i+1}. Write H_j for the coordinate projection onto indices ≥j. Set

    r_j(y)=sup_{f∈D_X} rank[H_j,φ(f)_y].

Here the bracket is the additive operator commutator. Each individual entry of the supremum is finite; it is the common bound that counts. A weight vector is a nonzero finitely supported vector on which every transported diagonal element acts by a scalar.

## Dichotomy for a prescribed isomorphism

The following are equivalent.

1. The isomorphism is a flip-conjugacy isomorphism followed by conjugation by a unit of R_Y.
2. The transported diagonal can be conjugated onto D_Y by a unit of R_Y.
3. All transported diagonal elements have a single finite displacement bound.
4. The orbit module has a transported weight vector for a nonmeagre set of y.
5. The set of y with finite r₀(y) is nonmeagre.
6. On some one orbit a single integer bounds r_j(y) for **all** j.

When these hold, every orbit module has a weight vector and the cut ranks are bounded uniformly over all y and j. When they fail, on an invariant dense Gδ there is no weight vector and every cut has unbounded ranks. More quantitatively, for every K there is a finite list of clopens of X and a gap bound L such that on every target orbit every interval of L successive cuts has some cut where the indicator of one listed clopen has commutator rank >K. The witnesses and the gap bound are allowed to depend on K. This last alternative is necessary for any isomorphism between systems which are not flip conjugate. It is not shown to occur.

## Proof

The rank test {r₀≤K} is closed by finite minors and r_j(y)=r₀(S^j y). Thus (6) gives a common bound everywhere by minimality, while (3) gives (6) directly. If (5) holds, apply the bounded-rank-space lemma of `cut77-review.md` at each good cut. Its elementary proof picks a sequence of matrices, test vectors and functionals, each new vector in the previous common kernel and each new functional annihilating previous ranges. Failure to terminate would force a nonzero squarefree top determinant term, impossible under a common rank bound: Boolean reduction leaves that term unchanged and a nonzero multilinear polynomial cannot vanish on the binary cube. Since individual commutators have finite matrix support, termination yields a radius r such that all crossing entries with **both** endpoints outside [−r,r] vanish. This is a closed condition for fixed r. Some r works on an open set. Visits there have uniformly bounded gaps, so any sufficiently distant pair of indices straddles such a cut well outside its exceptional interval on both sides. This proves (3), without an index theorem.

For the stronger pointwise fact that even a single finite r₀ gives a weight vector, see `cut77-review.md` and `audit77-review.md`. In the absence of any weight the cut extends from a cofinite subspace to a diagonal-linear finite-rank adjustment, gluing with a translate whose finite quotient support is disjoint. Its difference with its shift conjugate is diagonal-linear of finite rank and must vanish. The resulting map commutes with the whole orbit algebra, hence is scalar by clopen separation and the shift. Neither scalar differs from the cut by finite rank. This shortcut avoids any identification of K₁. For the alternative index proof the invariant kernel is preserved by U and U⁻¹ since they commute with the adjusted operator.

By simplicity, one weight vector supplies a whole basis by translation. In particular the span of the transported diagonal applied to δ₀ is finite dimensional. Nonmeagreness in (4) therefore gives an open set with a common support bound at δ₀ by closedness and Baire. To move that bound to finitely many other columns use the finite crossed-product expansion of φ⁻¹(u_Y^i), not invariance of the bound under shifting the basepoint. Minimality now gives (3). Conversely (3) gives finite-dimensional diagonal orbits on each column; commuting idempotents split, giving weights everywhere.

For (3)⇒(2) apply the rank-corrected matching in `baire77-review.md`. Each nonzero weight line has one binary representative; anchor it at its leftmost coordinate. A common displacement bound controls both the diameters and which anchors appear in any coordinate expansion. Exclusion of new candidates on an enlarged interval followed by uniqueness of expansions proves local persistence. Indexing the vectors by the relative dimensions at consecutive cuts gives an equivariant, locally constant matching to the ordinary basis, with both basis changes of uniformly bounded displacement. They are inverse elements of the crossed product. Maximal commutativity gives equality of diagonals. Finally (2)⇒(1) uses the two continuous integer orbit cocycles. In the oriented convention T₀=T^ε, ε=±1, correct the orbit identification by the signed difference of its forward half-orbit and the usual half-orbit. The corrected map H satisfies HS=T₀ H. The correcting permutation is a unit, and the only diagonal unit over the binary field is 1. Conversely (1) gives (3) by the finite widths of a unit and its inverse.

If (4) fails the exceptional weight locus is a meagre invariant Fσ by the countable vector tests. If (5) fails the finite cut locus is also meagre Fσ; finiteness does not depend on shifting the cut finitely far. This gives the residual conclusion. For the quantitative alternative, {r₀>K} is nonempty and open. Pick one witnessing indicator and a nonzero minor there. It persists on a nonempty open patch. Uniformly bounded gaps to that patch give the assertion, even with a single indicator for each K.

## Scope

The argument neither turns a dense exceptional orbit into a nonmeagre set nor establishes the existence of an isomorphism passing these tests for every isomorphic pair. Flux for the generator, a separate finite rank bound for each test, and abstract linear module growth do not supply the missing bound by the proposed arguments. The step-function and ray constructions in the attempts are not two-sided isomorphisms. No unconditional flip or Cartan uniqueness status should change on this basis.
