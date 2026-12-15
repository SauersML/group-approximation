# Reverse tree audit

**Pass**, including arbitrary varying coefficients, both applications and the Følner lift. In fact **exact edge groups suffice**, without exactness of vertex groups or coefficient algebras. See below.

Two wording cautions:

* Existence of projections for one fixed ultraproduct gives equality of those ultralimits. To conclude uniform ordinary convergence, require the hypothesis on all subsequences for varying amplifications (or all free ultrafilters and amplifications). Both applications supply them directly.
* Say “only the stop summand can raise the norm above the spatial norm.” This does not mean all vectors outside the canonical spatial copy lie in stops. Take Λ=ℤ translating its line, identity evaluations, scalar coefficients and constant orientation toward +∞. There are no stops, yet [δ_n] is orthogonal to every fixed δ_h. The trivial-edge outgoing representation has tensor form with its own coefficient representation, not necessarily a subrepresentation of the canonical copy.

## Proof checks

Take strong sums and path laws after passage to the Hilbert ultraproduct. Stop events are Borel by countability, and spectral measures give strong convergence without separability of the coefficient space. Adjacent paths differ by a shift even at a stop. Apply the triangle inequality to laws, not their square roots. The source orientation toward h v₁ at δ_h is covariant for all vertex orbits.

After untwisting, finite coset blocks use the entire vertex fiber. At coordinate n decompose either group Hilbert space into the orbits of the left H_j action, each a regular copy by injectivity. The block is an amplification of the same operator on finite sums of K_n ⊗ ℓ²H_j, independent of multiplicity. Take the supremum of finite block norms **after** ultralimits. Each source block is bounded by the coordinate full norm before taking limits via δ_{r_w h} ↔ δ_w ⊗ δ_h. There is no interchange of supremum and ultralimit or Schmidt-rank bound.

R_v and T_v reduce all vertex cocycles and coefficients, including adjoints. Distinct stops are orthogonal by the path argument. The stop map intertwines by π(r_{kw})π(r_{kw}⁻¹ k r_w)=π(k)π(r_w); its range is exactly the sum of the stops over that vertex orbit. For trivial edge groups, translates of chosen outgoing fundamental ranges are orthogonal and exhaustive in R_v. Restricting finite coefficient matrices to those fundamental ranges cannot increase their norms, which before restriction equal the corresponding matrix norms on K_ω by finite amplification. Finite scalar group windows are used for this comparison **only on representations in tensor form**. Eventual separation embeds the spatial copy into the target. Thus, writing Z for the spatial polynomial with β coefficients and M_j for the sum of target stops over orbit j, the proof gives

    ‖X_s‖ = ‖X_t‖ = max(‖Z‖, max_j ‖X_t restricted to M_j‖).

No mutual commutation of the coefficients is needed. Normalizing the source norm bounds each coefficient by its (k,1) entry; a failure of uniformity gives a subsequence failing on one fixed side with fixed gap.

## Applications and exactness obstruction

For signed domains Ad π(s_i)P_i⁻ = 1−P_i⁺. At rG the outgoing projections are Ad π(rg)P_i^± indexed by (g,i,±); eventual disjointness pair by pair suffices. A spare signed domain exists since its two signs cannot both be empty. Reading a reduced word from the right, a collision with the next forbidden domain would require an identity intervening letter and inverse successive free letters. The spare domain is missed at the end. Restricting to G and s₁Gs₁⁻¹ uses free-product normal form and isometric subgroup inclusion at all amplifications.

For the original fold the second vertex uses Q₁, not R₂, for complementarity. Translating Q₁≤R₂ by U₂(g) gives outgoing orthogonality. For a cyclically reduced alternating word the last label differs from the first i, so the rightmost letter acts on Q_i inside the needed R of its own label. The final image lies in t_i g C ⊊ t_i D: another allowed nonidentity g′≠g gives a disjoint nonempty t_i g′ C there. This proves separation with the original witnesses for |G|>2. Keep that qualification.

The nonexact free-tail example works: the first fresh letter determines the translating prefix and signed index. With C the union of both initial signs, aD⊂C. The finite-window obstruction has the right quantifiers: a single window per span and tolerance giving lower bounds at all matrix levels would give local 1-exactness by the basis perturbation. Exhaustive windows on a bad span therefore give norm-one varying polynomials with every fixed finite spatial compression bounded in the limit by 1−ε. The vertex comparison instead uses windows with an entire group fiber.

## Amenable edges and a strengthening

On the outgoing orbit of e let L=Stab(e), D=P_e H. Covariance gives π(L)D=D; D reduces all B_k, which commute with π(L). Inducing in stages gives the claimed representation on Λ/L with D fiber. The coefficient on δ_{r_{kw}m} of the translated lift is |F|^(−1/2)π(m)⁻¹π(c)ξ for m∈cF, while the lift of the translated vector has the same expression on F instead. Here c=r_{kw}⁻¹ k r_w. Different w give orthogonal output fibers for fixed k, so the squared error on a finite-support vector is

    Σ_w ‖ξ_w‖² |c(k,w)F △ F|/|F|.

One left Følner set controls the finitely many cocycles for the vector and S. The coefficients intertwine exactly, so the polynomial error is bounded by the maximal square-root ratio times Σ_k ‖B_k‖ times the vector norm. Take the supremum over vectors after this estimate, then over edge orbits. No uniform choice over all cosets is needed.

**Exact edge extension.** In this ultraproduct setup replace amenability of L by exactness of A=C*_r(L). Set P=∏ B(K_n) (bounded product), I={b: lim_ω ‖b_n‖=0}. For any fixed finite rectangular matrix of finite L-polynomials with coefficient sequences in P, its norm in (P/I) ⊗min A equals the ultralimit of its coordinate spatial norms. Indeed P ⊗min A has supremum coordinate norm by the faithful direct sum representation of P. Exactness of A identifies the desired quotient by I ⊗min A. Elements of that ideal have coordinate norms tending to zero along ω. Conversely, for the upper quotient norm bound cut the original element down to an ω-large set where coordinate norms are at most their ultralimit plus ε, discarding a central projection in I. The same proof works at finite matrix levels, padding rectangles. P/I acts faithfully on K_ω.

Compress Ind_L^Λ(D) to any finite coset rows and columns. Its entries are sums of B_k π(c(k,w)) restricted to D. Dropping the restriction only increases block norm. By injectivity on L the unrestricted block norm equals the ultralimit of the coordinate regular L-block norms, hence by the preceding paragraph the spatial L-block norm with β coefficients. This is a compression of Z under δ_{r_w l} ↔ δ_w ⊗ δ_l. Take the supremum over finite blocks. Thus exact edge stabilizers suffice for the outgoing estimate; only here is exactness used. The direct Følner argument remains self-contained in the amenable case.
