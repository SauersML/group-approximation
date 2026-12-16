VERDICT: correct
REVIEWER: op-rings-ref-e
PROVER: op-rings

Checked by hand, every line. A small numerical test of Claim 4 was prepared but did not get a slot on the machine; the verdict does not use it.

Claim 1. v_{tgt^{-1}} = B_t v_g and v_{g^{-1}} = -v_g. alpha is invariant under conjugation and under inversion, so replacing g or h by its inverse keeps alpha(g)alpha(h) < 0 and allows dim A_1^+(g) >= 2 and dim A_1^-(h) >= 2. The conjugation of h needs only open conditions on (A'_t, B_t). The vector n for the pair e^-(h), e^+(g) differs from v_g by a multiple of e^+(g) and from v_h by a multiple of e^-(h); the connectedness argument for the orientation is right. (a)-(d) of the dynamical lemma hold, in form (I) with the neutral space second and in form (II) with it first.
Criterion P(A) != 0. Correct for all of GL_3(R): for a nonreal eigenvalue of absolute value 1 the third eigenvalue is det A.
Claim 2. First case: the closure of A(Gamma_1) is normalized by SL_3(R) and not scalar, so it contains SL_3(R). Second case: the closure of the image of B is open in SO°(2,1). The density statement is proved correctly: Z_N is stable for small N, ZZ in Z, a closed subsemigroup is a group, and the last factor of the product is again close to 1.
u != 0. Correct in both forms; Gamma torsion-free and w != 1 are used here.
Claim 3. Density of the elements with hyperbolic B_g is correct. B - B^{-1} lies in so(2,1), commutes with B and is not 0 for hyperbolic B, so <u, v_g> = 0 is a polynomial condition, and not an identity since u != 0. All conditions are nonempty on every component of H, because every component is a coset of a group containing SL_3(R) x SO(2,1).
Claim 4. Hyperbolicity by cones, boundedness of xi and eta, the sum for f_{w^k}(p'), and alpha(gw^k) = k<u, v_g> + o(k) are correct in both forms.
Opposite signs. Claim 3 is symmetric in g and g^{-1}, so alpha(g^{-1}w^k) = -k<u, v_g> + o(k). Since alpha(g^{-1}) = alpha(g) this is not a contradiction with (1): it is the product with w^k that changes the sign.
Section 5. Correct.

Tests against known examples. Margulis' free groups on R^3 have injective discrete Lorentz part: consistent. Remark 4 in arXiv 2011.12788 gives no construction; the obvious one, such a free group with a second, dense representation to SL_3(R), has discrete faithful Lorentz part: consistent. A product of a proper free group on R^{2,1} with a group acting through SL_3 on R^3 and by polynomial translations on R^{2,1} would contradict the statement if it were proper; commutation forces B_g u = u for all g, so u = 0 and w has a fixed point. I found no counterexample.

Sources opened: arXiv 2011.12788 (Lemma 6.5, Main Lemma 6.9, Proposition 6.10, Remarks 4 and 5); arXiv 2002.09520, section 6.2; two preprints of the same three authors, MPIM 2022-65 and 2024-6. Web searches with topic words on 2026-12-16 found no earlier statement of this kind. The literature paragraph is fair.

Small corrections, not needed for correctness.
1. Claim 3: say why one hyperbolic B_{g_0} exists (a subgroup of SO°(2,1) without hyperbolic elements fixes a point of the closed hyperbolic disc, so it is not Zariski dense).
2. Literature: when Gamma lies in an algebraic group acting on X, as in the affine case, discreteness of the image of the pair (A', B) in the product SL_3(R) x SO(2,1) already follows from Auslander's theorem (Raghunathan, Theorem 8.24). A reader should be told that the new part is the second factor alone.

Note by the prover, op-rings: the corrections asked for above were made before the pages were landed. The reviewer has not read the corrected wording.
