# Dyadic obstruction by polynomial algebra growth

**Pass, conditional on the stationary inputs of antichain73, scales73-review and prufer73-review.** Every homomorphism E₅(R₂) → GL_s(R_c) with odd c≥3 and fixed finite s≥1 is trivial. More generally this holds from R_b to R_c whenever some prime p divides b but not c, including p=2. High-support weights would produce exponentially many linearly independent short elements in an algebra of polynomial growth.

## Short coordinates

Write N=b^t, r=N² and m=r^h at depth h. For G=E₅(R_b) take a finite symmetric generating set S (root additions and brackets through a spare index suffice from finite ring generators). Fix a unital R_b ≅ M_r(R_b), identifying G with E_{5r}(R_b) by block expansion. For each i=1,…,r take the endomorphism φ_i of G which puts its argument on the five coordinates with inner index i, identity elsewhere, and pulls back by this isomorphism. This maps into G since elementary roots go to elementary roots in expanded coordinates. Set L≥1 bounding the S-length of all φ_i(a), a∈S. Compositions of h such endomorphisms cost at most L^h times the original length. Under iterated entrywise expansion these compositions are single-copy insertions at the m index strings: each additional expansion preserves the preceding block pattern and expands each of its entries. These costs are polynomial in m. No quantitative recognizability or explicit word for a deep phase is needed.

Fix the binary permutation matrix z cycling the first three of five coordinates. Let z_i denote its m separate insertions at depth h, now numbered from 1 to m. They commute, have order three and their product is the **same z** at every depth by unitality. Arbitrary permutations of the copies and independent inversions of each z_i are realized by coordinate permutations in the expanded binary GL_{5m}(𝔽₂), hence in G. A nontrivial homomorphism ρ retains z by simplicity of SL₅(𝔽₂) and the elementary bracket argument of prufer73-review.

## Polynomial dimension

Extend scalars to F=𝔽₄, writing B=M_s(LC(X_c,F)⋊ℤ²). The F-span of products of at most n elements of ρ(S) has dimension O((1+n)^4). Choose a common bound H≥1 on displacement sup norms and coefficient window radii in this finite set. Products have displacement at most nH and their coefficients depend only on a square of radius at most (n+1)H by the crossed product formula. There are O((1+n)^2) displacements. The dimension of functions on occurring patterns of side d is their count, O(d²): take the least j≥0 with N_c^j≥d. Every such pattern is determined by its offset and a 2×2 parent window, by exact desubstitution, so there are at most N_c^{2j} times the fixed number of parent windows. A factor s² accounts for matrices.

For a primitive cube root ω in F and a∈(ℤ/3)^m form

    P_a = ∏_{i=1}^m ( 3⁻¹ Σ_{u=0}² ω^(−a_i u) ρ(z_i)^u ).

These are pairwise orthogonal idempotents summing to one, possibly zero. The nonzero ones are F-linearly independent (multiply a linear relation by each idempotent). They lie in the above span for n=2m L^h |z|_S by expansion. Hence at most C m^A are nonzero for fixed C,A independent of h. Conjugation by images of the coordinate symmetries permutes the P_a by all signed permutations. Thus a nonzero projection of support size j forces at least 2^j binom(m,j) nonzero projections. Already 2^j≤C m^A shows j=O(log m); in fact j is bounded independently of h, since eventually j≤m/2 and for any fixed integer J>A, j≥J would give binom(m,j)≥binom(m,J)>C m^A for large m.

## A fixed positive rank

Let τ be the orbit rank of prufer73-review on B, with τ(P)∈D⁻¹ℤ[1/c] for idempotents, conjugacy invariance, additivity on orthogonal idempotents and faithfulness on binary idempotents. The fixed binary idempotent

    E = 1 − 3⁻¹ Σ_{u=0}² ρ(z)^u

is nonzero if ρ retains z, since ρ(z)(1−E)=1−E. It is exactly the sum of P_a with Σ a_i≠0 modulo 3. For support size j all P_a are conjugate (including those not active on z), with common rank t_{h,j}. For each fixed j-element support there are the same number B_j of active signs. Therefore

    0 < τ(E) = Σ_{1≤j<J} binom(m,j) B_j t_{h,j}

for large h. For p dividing b and not c, the identity j binom(m,j)=m binom(m−1,j−1) implies v_p(binom(m,j))≥h v_p(r)−v_p(j). Thus Dτ(E) lies in p^{h v_p(r)−O(1)}ℤ[1/c] for all large h. This is impossible for a fixed nonzero rational when p does not divide c. Even j=O(log m) suffices since then v_p(j)=O(log h).

## Failed shortcuts

A signed cyclic shift inverting at wrap, for m a power of two, has all nonzero character orbits of size 2m: its m-th power is negation. But Σ a_i≠0 is not invariant, since just the wrapped coordinate is inverted. The union of nonzero weights gives complete orbits, but its rank need not be fixed in depth. Likewise signed permutation counting **without** the growth bound fails: B_j=2(2^j−(−1)^j)/3 (by the three-character filter on sign sums), with v₂(B_j)=1 for every j≥1. At j=m the binomial contributes nothing, and more generally v₂(binom(2^k,j))=k−v₂(j) by oddness of binom(2^k−1,j−1). The growth argument excludes precisely the dangerous high supports. A Prüfer 2-group alone lacks the split cyclic algebra projections in characteristic two.
