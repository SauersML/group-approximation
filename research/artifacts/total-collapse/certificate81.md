# One finite rank test for a prescribed shift-ring isomorphism

Research note, 15 December 2026. Let φ be a ring isomorphism between the binary algebraic crossed products of infinite minimal two-sided subshifts X and Y. Write U=φ(u_X), and choose a common integer radius w≥1 bounding the propagation of U and its inverse. On the target orbit at y use finite binary columns M_y with an action of R=𝔽₂[t,t⁻¹] given by t=U_y. Put K=𝔽₂(t).

**Criterion.** The following are equivalent:

1. The given φ is induced by a conjugacy or flip conjugacy followed by conjugation by a unit.
2. On at least one target orbit the K-dimension of K⊗_R M_y is one.
3. Some occurring finite segment has rational transmission rank one, as defined below.
4. For infinitely many distinct monic irreducibles q other than t, the dimension of M_y/qM_y over R/(q) is one on at least one orbit (the orbit may depend on q).

In that case each orbit module is free of rank one over R and item 4 holds at every such prime on every orbit. This improves the bounded-power-width criterion of shift80 by giving a **finite positive witness** involving just the shift image. No upper bound on the required search length is asserted. The proof does not show that every isomorphism has this property.

## The finite test

At a cut i record the 2w coordinates in [i−w,i+w). On an interval [a,b), impose the rows of (U_yᵀ−tI)f=0 on the unknown coordinates in [a−w,b+w), over K. Let n, n_L, n_R and n_LR be the four nullities obtained respectively with no additional constraint, with the left state zero, with the right state zero and with both states zero. Test

    n − n_L − n_R + n_LR = 1.

Only a finite target word is required to read the entries. It must actually occur in Y. The displayed expression is the dimension transmitted from one boundary to the other: for the relation of the two states this is dimension of domain minus dimension of the subspace related to zero. There is no requirement of invertible outer diagonals or a transfer matrix for the raw equations. Overlapping boundary words are allowed.

## Why one segment can suffice

On concatenating intervals the relations compose by gluing, so transmission rank cannot increase. Its minimum r is realized and the realizing word recurs with bounded gaps by minimality. All sufficiently long intervals on every orbit therefore have exactly that rank. The crucial point is that the minimum is also the dimension of the space of **global** solutions, not just an upper bound. See `transfer81-review.md` for the full proof. At each seam the image coming from a long left interval intersects the domain continuing through a long right interval in a space of dimension r. Equality under composition preserves both outer boundary quotients. An ambiguity starting and ending at zero would give a compactly supported solution, impossible by the nonzero leading term of the principal determinant over K. Thus the seam space represents each quotient faithfully, and the long blocks restrict to isomorphisms between these spaces. Gluing in both directions realizes all r dimensions. In particular no nonzero full solution vanishes on even one collar.

The solutions identify with the K-dual of K⊗_R M_y by evaluating on coordinates. Finite rows and finite columns are torsion free over R: any nonzero finite witness for a polynomial kernel persists on a nonempty clopen patch, so using it as the origin row or column there and zero elsewhere constructs a nonzero ring annihilator. Pulling back is impossible because the extreme translation degrees of any nonzero Laurent polynomial in u_X cannot cancel upon multiplication by a nonzero element. Thus 1≤r≤2w. A rank-one finite segment gives r=1, and conversely the minimum is attained. Under item 1 the orbit action of U is similar to the bilateral shift or its inverse, which gives item 2 directly.

## No silent loss at almost all specializations

For each q repeat the transfer proof at λ=t mod q. Neither U−λ nor its transpose has a finite kernel, by applying q(U) or its transpose and using scalar extension. Here use independence of the rows on the **enlarged** interval, not a claim that every specialized principal minor stays nonsingular. The common global solution dimension r_q equals the residue dimension in item 4. If r_q were zero, q(U) would map finite columns onto finite columns on every orbit. Patch the local preimages of the origin coordinate using a finite clopen refinement to obtain a right inverse in the ring. In the source ring multiplication by q(u_X) increases translation width by the positive degree of q, so this is impossible. Conversely r_q≤r by lifting independent residues, dividing any proposed relation by its common q-power and reducing. This needs torsion freedom, not finite generation.

The finite-minor check in `special81-review.md` gives r_q=r outside a finite set independent of y. Choose N so all rational segments of length at least N have rank r. Preserve the four nullities on just the finitely many N and 2N systems by excluding the prime factors of chosen maximal minors. On each N-grid, adjacent rank equalities now give the seam isomorphisms again. No exclusion of primes from infinitely many longer determinants is needed. This proves the equivalence with item 4.

## From rank one to a bounded power tube

Assume r=1. Fix one orbit and identify M_y with a submodule of K. A priori, torsion-free rank one need not imply cyclicity. For every q, a nonzero homomorphism M_y→R/(q) exists and is nonzero on some coordinate in **every** collar. Such a coordinate has minimum q-valuation among all elements of M_y: otherwise it is divisible by q inside the fractional ideal generated by itself and a lower-valuation element. The fractional ideals generated by two collars therefore have the same valuations at every prime of R, so are identical. Since collars cover the line each generates M_y.

Now apply `rank81-review.md`, section Uniform speed and width. Briefly, the primitive generator w_j of the collar at j can be chosen by writing e_j=P_j(U)w_j with least exponent of P_j zero. Ratios on two adjacent collars are determined by finitely many polynomial identities which persist locally. Thus compactness and Bézout give uniform bounds for the degree of P_j, the support radius of w_j about j and the difference n_{j+1}−n_j, where w_j=U^{n_j}w₀. Nonvanishing and propagation imply |k−j|≤2A+w|n_k−n_j| for a fixed A. Consequently both ends escape; they go to opposite ends because the coordinate expansions span all Laurent powers. After orientation, bounded increments and this last inequality bound every backtrack. Counting independent coordinate vectors between two indices bounds the exponent difference from below up to a constant. Counting independent Laurent powers between their exponents, using bounded increments to find nearby generators, gives the reverse inequality. Hence n_j=σj+O(1) with σ=±1. All U^a e_j are then supported within a fixed distance of j+σa. A single dense orbit propagates this bound to the entire target for each a. Apply `binary-shift-image-detects-flip-straightening` to conclude item 1.

## Checks and remaining gap

The rank review includes a second proof via a conserved cut tensor, and a counterexample to dropping the shift-image assumption. In two-site cells the matrix with rows (0,z) and (1,z), z the cell shift, has primitive index but gives the noncyclic rank-one module R[(1+t)⁻¹]. In this case 1+U is invertible. The specialization obstruction is essential. The transfer argument avoids assuming bounded valuations for an infinite formal recurrence and avoids assuming finite generation before proving it. No proof is known here that a rank-two or higher transfer system is impossible for a shift image. A search that has not found a rank-one word is not a negative certificate.
