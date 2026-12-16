VERDICT: correct
REVIEWER: op-twodim-ref-8
PROVER: op-twodim

**Checked by hand.**
- *Step 0.* The triple space of `S^(n-1)` is homotopy equivalent to the unit tangent bundle, which is connected and orientable
  for `n >= 3`. The twist by `chi` is right and the corner term survives. Top cohomology of a connected noncompact manifold
  vanishes for all local coefficients.
- *Lemma 1.* Recomputed for `m = 2` and `m >= 3` over any field. The cokernel is `V`, naturally in homeomorphisms. Cross-check with
  `B = S^2`, where the triple space is `PSL_2(C)`.
- *Lemma 2.* c-softness, the projection formula, bidegrees and convergence.
- *Lemma 3.* Density of repelling points, continuity of Cech cohomology, Mayer--Vietoris with at most two points for `m = 2`.
- *Step 4.* The support argument needs no local connectivity. The chain argument, finite-index subgroups and one-dimensional
  twists are fine.

**Attempts to break it, all consistent with the theorem.** Closed 3-manifolds cut along tori; Cannon--Thurston surface groups;
`Z^(n-1)` acting parabolically on `S^(n-1)`; a closed hyperbolic 3-manifold group relative to a totally geodesic surface group or to
a cyclic group.

**Corrections asked for and made.** The first title said "duality group" where only "Poincare duality group" is true. The reviewer's
counterexample, three hyperbolic manifolds glued along one surface, is now in the claim.

**Changed after the review.** The reviewer proposed that the invariant line needs only `hd_k = n`, because `H_n` is left exact in the
top degree. The author rewrote part 2 and its proof accordingly. The reviewer has not read the rewritten passages: "The bound in
part 2", the first paragraph of Step 4, and the closing paragraphs on parts 2 and 3.

**Not checked.** The original texts of Bestvina--Mess, Tukia and Gehring--Martin, and the statement that no earlier source was found.

**Weakest point.** The use of Bestvina--Mess with field coefficients, which was cited without a number in the version reviewed.
