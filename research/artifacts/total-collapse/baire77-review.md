# Orbit-module Baire criterion and continuous straightening

For infinite minimal two-sided subshifts (X,T),(Y,S), put R_X=LC(X,𝔽₂)⋊ℤ, D_X=LC(X,𝔽₂), and similarly on Y. In V_y=𝔽₂^{(ℤ)}, let u_Yδ_i=δ_{i+1}, fδ_i=f(S^i y)δ_i. The following are equivalent **for a fixed ring isomorphism φ:R_X→R_Y**:

1. Nonmeagrely many y admit a nonzero φ(D_X)-weight vector in V_y.
2. φ(D_X) has a common displacement bound R independent of the function.
3. Some unit B of R_Y has B⁻¹φ(D_X)B=D_Y.
4. φ is a flip-conjugacy isomorphism followed by an inner automorphism.
5. Every V_y pulled back along φ is isomorphic to an X orbit module.

In particular the criterion is symmetric under inversion. No involution preservation is needed.

## Getting a common bound

Freeness gives simplicity of V_y by clopen cuts on finite supports and translation. A nonzero weight vector generates it over R_X, and its translates by φ(u_X)^n are nonzero vectors of distinct weights T^n x, where x is the original weight (binary characters on D_X are evaluations by compactness). They form a basis by clopen separation, with no other weight lines. In particular δ₀ is a finite linear combination. Hence the closed sets

    F_N={y: φ(f)δ₀ is supported in [−N,N] for every f∈D_X}

cover the good set. Closedness follows coefficientwise. Some F_N contains a nonempty open U. Finitely many S^i U cover Y. At y∈U expand φ⁻¹(u_Y^i)=Σ_k u_X^k g_{ik}; then

    φ(f)δ_i = Σ_k φ(u_X^k) φ((f∘T^k)g_{ik})δ₀.

This has support bounded independently of f and y∈U for those finitely many i. Recenter by −i at S^i y; covariance gives a uniform bound on every column at every point, hence on the algebra itself. Merely translating F_N without the expansion would not justify this.

## Local constancy of the basis data

Conversely under (2), φ(D_X)δ_i is a finite-dimensional invariant space supported in [i−R,i+R]. It splits into weight spaces by simultaneous diagonalization of commuting idempotents (successively split any nonscalar restriction). Thus all V_y are good, with unique binary weight basis W_y as above. Every weight vector w occurring in δ_i lies in that interval: choose f isolating its weight among those occurring. Every w occurs somewhere since the δ_i span. Hence each w has diameter at most L=2R; write a(w)=min supp w. The expansion of δ_i uses only anchors in [i−R,i+R].

For each fixed finite interval I the list of vectors in W_y anchored in I is locally constant. There are only finitely many candidates, and membership of a given nonzero v is closed: for all f, φ(f)v belongs to {0,v}. Near y no new candidates can enter, even on the larger interval J=[min I−R,max I+L+R]. Each old w anchored in I is a sum of δ_i on [min I,max I+L], so its expansion at a nearby point uses only vectors anchored in J, hence only members of W_y. Uniqueness of expansion at y forces w itself to persist. Closedness alone would not prove this. On each such patch the weight varies continuously since each f(x(w)) is read off φ(f)w.

## Continuous equivariant matching without an origin

For a cut j let H_j span weights anchored strictly below j, E_j span δ_i with i<j. Then

    E_{j−R} ⊆ H_j ⊆ E_{j+L}.

Define b_j=dim(H_j/E_{j−R})−R. This is bounded and locally constant: project onto [j−R,j+L) and compute rank using only anchors in [j−R−L,j). Comparing consecutive cuts modulo the same lower E gives

    (j+1+b_{j+1}) − (j+b_j) = #{w:a(w)=j}.

Assign weights anchored at j in lexicographic order of their binary strings on [j,j+L] to the consecutive labels [j+b_j,j+1+b_{j+1}). These intervals partition ℤ, allowing empty intervals, as b is bounded. This rule commutes with recentering: at Sy vectors shift by −1 and so do labels. Both the label displacement from the anchor and the distance of each δ_i from its constituent labels are bounded. The vector with a given label is locally constant by the finite-window argument. The inverse expansion is locally constant too, since it can be solved uniquely using only that bounded list of labels.

Thus B_y taking δ_i to weight vector number i and B_y⁻¹ form covariant finite-band matrices with locally constant zeroth column. They are precisely the orbit matrices of B,B⁻¹∈R_Y (read coefficients of u_Y^k g_k from column zero). The orbit matrices jointly detect equality. Now B⁻¹φ(D_X)B is diagonal and equals D_Y by maximal commutativity: commuting with clopens kills every off-diagonal entry on free orbits. This proves (3).

## Straightening the cocycle

Write ψ=Ad(B⁻¹)φ. Stone duality gives ψ(f)=f∘h for a homeomorphism h:Y→X. A diagonal normalizing unit permutes the coordinate lines in each orbit module because they are precisely the weight lines, and over 𝔽₂ no scalar factor remains. Its displacement at zero is locally constant and bounded, read from the zeroth column. Apply this both to ψ(u_X) and ψ⁻¹(u_Y): h takes S orbits bijectively to T orbits with continuous integer one-step cocycles in both directions. Indeed ψ(u_X) sends δ₀ to δ_k with h(S^k y)=T h(y); the reverse formula is analogous.

Write h(S^n y)=T^{p_y(n)}h(y). These are permutations of ℤ fixing 0, with both p and p⁻¹ having adjacent jumps bounded by a common M≥1. Thus |p_y(n)|≥|n|/M and the sign on n>M² is constant along that tail; the negative tail has the opposite sign by surjectivity. Orientation is locally constant by evaluation at M²+1 and S-invariant by p_{Sy}(n)=p_y(n+1)−p_y(1). Minimality makes it constant. Replace T by T⁻¹ if needed and correspondingly negate p so the orientation is positive.

Let A_y=p_y(ℕ₀), P=ℕ₀, and d(y)=#(A_y∖P)−#(P∖A_y). The difference is finite and locally determined: only |n|≤M² can contribute sign mismatches, and p_y(n) is continuous for fixed n. Since A_{Sy}=(A_y∖{0})−p_y(1), signed cardinality relative to P gives

    d(Sy)=d(y)−1+p_y(1).

Here translating a set by −c adds c to the signed difference, as checked first on P. Consequently H(y)=T^{−d(y)}h(y) satisfies HS=T H in the oriented convention. It maps each orbit bijectively to the same target orbit as h, hence is a homeomorphism by compactness. The adjustment q=h⁻¹H on Y is a variable S-shift with continuous bounded displacement, by the inverse cocycle and finite range of d. Its permutation unit Q satisfies Q⁻¹ψ(f)Q=f∘H. The conjugated generator then implements the oriented shift on the diagonal, so equals the corresponding u_Y^{±1}: their quotient centralizes D_Y and the diagonal has only the identity unit. Undoing the inner adjustments proves (4).

A flip conjugacy gives the orbit-module identification by relabeling positions with the corresponding sign; conjugating by any unit just changes basis. Thus (4)⇒(5)⇒(1).

## Limits

The good set is invariant and Fσ (take the countable union over nonzero finitely supported binary vectors of the closed weight tests). One good orbit gives density, not the category hypothesis by topology alone. A dense countable union of closed sets need not give any interior; nor does positive invariant measure alone imply nonmeagreness by general topology. No counterexample among ring isomorphisms is claimed. Flip conjugacy produces *some* good isomorphism, not automatically the criterion for an arbitrarily prescribed φ. An inner shear already need not preserve the literal diagonal: take 1+u_Y 1_C with C nonempty clopen disjoint from SC, and conjugate 1_C. Finally, the rank correction uses the ordered line, not a general lattice, and the trivial diagonal unit group and unique nonzero representative of each line use binary coefficients.
