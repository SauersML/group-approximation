# Detection audit for unstable68

Pass. Replace Laurent detection by the following one-sided determinant. This also proves the invariant formula independently of marker choices. The finite chart field calculation remains separate.

Fix x and a cut c. On n copies of the algebraic direct sum over sites ≥c let A_c(a)=P_c a P_c be the orbit matrix compressed to this half-line. Send each free root generator to the invertible shear 1+E_ij A_c(a), giving a free-group evaluation U_c. For a matrix-trivial word W of total propagation bound r (sum of layer radii), U_c(W) differs from identity only in the square of sites [c,c+r): a missing path visits a site below c and both endpoints must lie within r of it. Let d_c(W) be the determinant on that square. More generally for I+F with F finite rank take the determinant on any finite-dimensional space containing im F; this is independent by enlargement since the quotient action is identity. It is multiplicative by a common enlargement and conjugation invariant by transporting the space.

Addition and independence hold literally. The composition relator [x_ij(a),x_jl(b)]x_il(−ab) evaluates to a shear with coefficient

    A_c(a) A_c(b) − A_c(ab) = −P_c a (1−P_c) b P_c,

of finite support, hence determinant one. Thus d_c kills the normal closure and descends to the Steinberg kernel; no ring specialization is needed.

Compare c and c+1 by extending every latter shear by identity on site c. For each letter the ratio is a finite-support shear (only discarded site row and column), determinant one. The word ratio is a product of conjugates of these ratios, so d_c(W)=d_{c+1}(W). Replacing x by Tx shifts the cut by one, and only finitely many clopen coefficient evaluations enter the square determinant. Thus d_0 belongs to LC(X,k*)^T. At a tile start c this equals the opened right determinant, since paths from the first r sites cannot see the far cut for length >2r. The two-chart argument now proves injectivity of d_0.

For [g,h]=ghg⁻¹h⁻¹ and forward shift, the compressed h₁₃(u) word is a signed permutation: the opened w₁₃(u) pairs 3_j with 1_{j+1} for j≥c, fixing 1_c. After w₁₃(1)⁻¹ on the right, 1_j goes to 1_{j+1}, 3_j to 3_{j−1} for j>c, and 3_c to 1_c up to signs. Conjugating diag(f,f⁻¹,1) then dividing changes only 1_c by f(x)⁻¹. Thus d_0(C(f))=f⁻¹, not f. The inverse to f↦C(f) is W↦d_0(W)⁻¹. This proves multiplicativity and symbol detection without Laurent input. Centrality also follows from conjugation invariance and injectivity.

## Original specialization and homology

The Laurent route works too. Restrict a purported finite derivation by the unital restriction map to a nonempty invariant clopen piece. Write a=Σ a_i u^i with left coefficients. Choose two positions s,s+p with identical radius-2D windows simultaneously for every coefficient in the finite derivation, D bounding all bandwidths, p>4D arbitrarily large by repeated forward color. Send each listed a to Σ diag(a_i(T^{s+j}x))_{0≤j<p} V^i, V the cyclic shift with one wrap X. In products b_l needed at j−i agrees with that at (j−i) mod p by those windows; scalar wrap factors commute and V^i V^l=V^{i+l}. Thus every listed relation transfers, not an asserted homomorphism on the whole ring. Expansion gives the single {X,α} by the matching calculation in symbol67-review.md, with no factor p. The commutator convention gives h(Xα)h(X)⁻¹h(α)⁻¹; tame map conventions may invert the field answer without changing detection.

Given the fine presentation, the preferred lifts argument passes: four distinct indices suffice for the bracket identity and a spare regular index always exists. Every central extension of St splits by those lifts; St is perfect by product brackets. Pull any central extension of E back to St and split; projecting the section gives a map from St over E, unique since two maps differ by a homomorphism to the central kernel and St is perfect. Thus St→E is universal and its kernel identifies with H₂(E,ℤ); applying the same criterion to id on St gives H₂(St,ℤ)=0. E is perfect as a quotient. No stable homology assertion is required.
