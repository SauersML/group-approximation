# Rank one at one orbit suffices

**Verdict: yes.** The proposed specialization and collar argument works. Below I also give a direct cut proof requiring no transfer. Let R=F₂[t,t⁻¹], K=Frac R, M=finite columns with t=U, N=finite rows with t acting by right multiplication by U. Both are torsion free on every orbit: a nonzero finite kernel witness persists on a clopen patch and gives a nonzero right or left annihilator in the ring by using translates as columns or rows, impossible for a nonzero Laurent polynomial in the source shift by extreme degrees. Let r≥1 bound the propagation of U and its inverse. Let B_j be the R-span of the coordinates in [j−r,j+r).

## Specialization route

By transfer81-review applied rationally, rank one on one orbit implies rank one on every orbit. Embed M into K. For any prime p of R use the field k=R/(p) with λ=t mod p. Neither U−λ nor its transpose has finite kernel by polynomial torsion freedom after scalar extension (p(U) remains injective on either side since field extension is flat). The transfer proof works here: replace the principal-minor proof of row independence on an interval by independence of the full rows on the enlarged interval, since a dependence would give a finite kernel on the other side. Boundary injectivity still follows by zero extension. Thus the solution dimension of (Uᵀ−λ)f=0 is constant and a nonzero solution cannot vanish on any collar. These solutions are Hom_R(M,k). Dimension zero everywhere would imply M=pM everywhere by taking a linear functional on M/pM. Then p(U) has a right inverse in the ring: solve p(U)v=e₀ at each point, extend each finite witness to a clopen neighborhood and assemble origin columns by a finite clopen refinement. This contradicts extreme degrees in the source ring.

Thus every collar contains a coordinate x with f(x) nonzero. Its p-valuation is minimal in M: if z∈M had lower valuation, then x∈p(Rx+Rz) by taking the fractional gcd, impossible. This works separately for every prime. Therefore B_j=B_0 for all j (principal fractional ideals are determined by prime valuations), hence B_j=M. No Baire or finite-prime uniformity is needed.

## Alternative direct proof without transfer

Use index ±1 from mono80-review. For H_j the projection onto coordinates ≥j, regard C_j=[H_j,U] as a finite matrix, hence a sum of column-row tensors in M⊗_{F₂}N. Its image Ω in M⊗_R N is independent of j since differences are commutators with finite matrices, killed by balancing. It is nonzero: the F₂-linear functional on the tensor product given by v⊗f ↦ f U⁻¹v is balanced, and on C_j gives the finite trace of U⁻¹ H_j U−H_j, the index modulo two. Indeed the two projections coincide outside a finite window and preserve a sufficiently large window; there trace difference is rank difference modulo two, the relative dimension of their images up to sign. Thus Ω also survives in M_K⊗_K N_K since torsion-free modules over a PID are flat and their tensor product is torsion free.

Now Ω belongs rationally to (B_j)_K⊗ N_K at every cut, since rows of the commutator outside that window vanish. A rank-one B_j at a single orbit and cut is a finite open witness: for each coordinate in the window specify a nontrivial polynomial relation to the first one; torsion freedom makes these sufficient. Such cuts recur syndetically in every orbit by minimality. In each fixed orbit all those rational lines agree, since contracting Ω by a suitable K-functional on N_K gives one nonzero vector on every line. Their common line contains every coordinate: for two such cuts i<k, the sum of B_i+B_k with the F₂-span of [i,k) is stable under U and U⁻¹ by propagation. Its quotient modulo B_i+B_k is finite dimensional over F₂, hence torsion. Rationally all intervening coordinates are therefore on the line. This proves rank one everywhere.

Identify M with a submodule of K on each orbit up to common multiplier. Write h_j=−min ord_p(e_l) for l in [j−r,j+r), with p any prime of R. For i<j<k,

    B_i ∩ B_k ⊆ B_j,    hence h_j ≥ min(h_i,h_k).

Indeed modulo B_j the left and right halves split as R-modules: H_j preserves B_j because its commutators with U and U⁻¹ land in B_j and on the window it just selects coordinates. On B_i modulo B_j it is zero and on B_k it is identity, including when windows overlap. The ideal inequality follows by localization at p.

Each difference h_{j+1}−h_j is a locally constant function of the shifted target point. Rational ratios of coordinates in the union of adjacent windows are uniquely determined by finite polynomial identities, which persist on a clopen neighborhood. If a positive difference occurs, it recurs syndetically on every orbit; no negative difference can occur, since a decrease followed by an increase violates the displayed inequality (take the first later increase). Thus heights are unbounded above on every orbit. The same follows to the left if a negative difference occurs. Unbounded heights imply pM=M by the fractional gcd argument above, impossible on all orbits by the clopen right inverse argument. Thus every prime height is constant along every orbit, again giving B_j=M.

## Uniform speed and width for either route

Choose generators w_j of B_j with e_j=P_j(U)w_j, normalized so the least exponent of P_j is zero (unique over F₂). By local ratio witnesses and taking a fractional gcd, w_j is a Laurent combination of window coordinates with uniformly bounded exponents, P_j has uniformly bounded degree D, and w_{j+1}=U^{d_j}w_j with |d_j|≤L uniformly (take L≥1). Indeed these data are locally constant at the origin by the finite relations on two adjacent windows and compactness. In particular w_j is supported within A of j for a uniform A.

On one orbit set w_j=U^{n_j}w₀, n₀=0. Then |n_{j+1}−n_j|≤L and

    |k−j| ≤ 2A+r|n_k−n_j|

by support and nonvanishing. Each end therefore escapes to one of ±∞, and they escape to opposite ends because the e_j span all Laurent powers while their Laurent exponents lie in [n_j,n_j+D]. Write m_j=σn_j with σ chosen so m_j→+∞ at the right. Backtracking is uniformly bounded: if i<j and m_i>m_j, some k≥j has |m_k−m_i|≤L, so j−i≤2A+rL and m_i−m_j≤C=L(2A+rL).

For i<j, the j−i+1 independent e_l for i≤l≤j have oriented Laurent exponents in [m_i−C−D,m_j+C+D], whence j−i≤m_j−m_i+2C+2D. Conversely if m_i≤m_j each integer b between m_i and m_j lies within L of m_l for some i≤l≤j by bounded jumps. Thus the independent U^{σb}w₀ all fit in [i−A−rL,j+A+rL], giving m_j−m_i≤j−i+2A+2rL. Hence n_j=σj+O(1) uniformly.

For any integer a, U^a e_j=U^{a+n_j−n_{j+σa}}P_j(U) w_{j+σa} is therefore supported within a fixed radius of j+σa. The sign is common to all orbits: take one dense orbit and propagate the resulting entrywise bounds for each fixed a to its closure. This proves the width criterion of shift80, hence straightening.

## Without the isomorphism

On the line made of two-site cells let q be the cell shift. The matrix [[0,q],[1,q]] over F₂[q,q⁻¹] has index +1 (swap, a single-track shift and a shear), and its module with t acting by that matrix is F₂[t,t⁻¹,(1+t)⁻¹] since t²=q(1+t). Indeed the first coordinate generates over F₂[q,q⁻¹,t] with monic relation t²+qt+q, and t,1+t are units in the quotient. It is torsion free of Laurent rank one and noncyclic. The periodic rule works over a minimal aperiodic subshift with a clopen period-two factor. Here 1+U is a unit, exactly what is impossible for a shift image.
