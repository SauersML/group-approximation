# Surplus audit and stable rank ONE by reserving boundary slots

For any field k, nonempty compact zero-dimensional Hausdorff X and free ℤ^d-action, d≥1, put R=LC(X,k)⋊ℤ^d. Use the shift u^v carrying the j-th site to j+v and f diagonal with entries f(T^j x) on the orbit based at x. These representations jointly detect identities by the column at zero. Conversely any finite-propagation covariant family with locally constant column at zero is in R: the coefficient of u^v on the right is exactly the v-th entry of this column. All tile bases, basis changes, projections, identifications of equally sized slots, etc. below use a fixed choice for each clopen tile type. With uniformly bounded tile diameters these therefore belong to R. Equivalently one can work in the category of right R-modules: a coordinate subset with projection e represents eR, and a map into gR is left multiplication by an element of gRe. All direct sums below are decompositions by such idempotents after tile basis changes. This convention ensures that split epimorphisms, their sections, and inverses in the argument really are over the ring, even when maps cross tiles.

## Range two, no minimality

Take tiles I with enlarged output I+K of size ≤2|I| for the common finite propagation set K containing 0. For each tile use all columns with input there, never truncate the output. Let M=[a_I b_I], N=c_I, L=im N, W=im M+L. Then dim ker(M mod L)=2|I|−dim W+dim L ≥dim L. On this kernel prescribe a map onto L, subtract M there, lift via N and extend arbitrarily to obtain Z=[P Q] with M+NZ onto W. Lift N via M+NZ to a column (U,V). Each P,Q,U,V is a square tile matrix. Use finite clopen types recording shape and column data (every coefficient has finite image). Globally c=(a+cP)U+(b+cQ)V because the intermediate vectors stay in the input tile; output overlap is irrelevant. If aα+bβ+cγ=1 use α+Uδ,β+Vδ with δ=γ−Pα−Qβ as the new witnesses. This passes, including finite fields.

## Range one, with minimality

Suppose aR+bR=R and b≠0. Use a large clopen tiling with the following property. Let each tile have h sites, r boundary sites whose K-neighborhood is not contained in the tile, and h−r interior sites, K containing the propagation of a,b and zero. Write a₀,b₀ for their restrictions to interior inputs; these are tile maps. Require

    p=rank(b₀ on this tile) ≥ 2r.

The quantities vary by tile. Denote the whole coordinate module by V=R_R. Choose an output decomposition V=W⊕Q⊕P by tile bases: P is the image of b₀ (tile dimension p); W is a lift of the image of a₀ modulo P (dimension w); Q completes the decomposition (dimension q=h−w−p). Thus all maps into P can be added freely as b times a map, using a tilewise section of b₀.

Choose an input decomposition for a. On interior inputs, select w columns forming an isomorphism onto W modulo P, and use a basis of the kernel modulo P for the rest. Denote the first summand by W′ and the boundary inputs by F. The remaining h−r−w=p+q−r kernel columns split into G,Q′,L of sizes r,q,p−2r respectively. Identify G with the boundary inputs for b, Q′ with Q, W′ with W by the displayed isomorphism, and P with F⊕G⊕L, tilewise. All are legal because p≥2r. Let D=F⊕G.

Modulo P, add b on the G columns using this identification (zero addition elsewhere). Thus the adjusted map, ordered on inputs W⊕D⊕Q⊕L and outputs W⊕Q, is

    (w,x,z,l) ↦ (w+t x, f x),

where t and f are the W and Q components of [a on boundary, b on boundary]. In particular f:D→Q has a section s:Q→D in the right-module category: restrict a right inverse of [a b] to Q and keep just the boundary components of both inputs, since both interior maps have zero Q component. **No compression of that inverse is required.**

Complete using the freely adjustable P rows. The full map into W⊕Q⊕D⊕L is

    (w,x,z,l) ↦ (w+t x, f x, (1−s f)x+s z, l).

Its inverse on (v,y,d,l) takes x=(1−s f)d+s y, z=f d, w=v−t x, and l unchanged. The new map is literally a+bX: first add the boundary map on G, then lift the difference from the prescribed P component via the interior section of b₀. This proves reducibility to a unit for every b≠0. If b=0 and ac=1, apply the result to [c,1−ca] if the second entry is nonzero; the resulting unit c+(1−ca)X has left inverse a, so a is a unit. If ca=1 already, nothing is needed. Hence Bass stable rank is one.

## Clopen tiles with the estimates

For d=1 use successive clopen markers with gaps H to 2H−1 by the usual greedy maximal separation construction. The boundary is uniformly bounded. If b≠0, some coefficient is nonzero on a nonempty clopen U. Minimality gives uniformly syndetic hits to U by compactness. Thus arbitrarily many interior sites in every sufficiently long tile have nonzero b columns with pairwise disjoint supports, proving the required rank estimate.

For any fixed d use Euclidean distance. Choose clopen markers separated by at least H and covering within H: take a finite clopen cover whose individual members are disjoint from their shifts by every nonzero lattice vector of norm <H (freeness and compactness), greedily adding from each member the part not yet within distance <H of a marker. Assign each lattice site to its nearest marker, breaking ties by lexicographic order of marker coordinates (translation invariant). The cell about m lies within H of m and contains the lattice ball of radius H/3 about m. The shape and level data are clopen, determined by finitely many tests near m, and there are finitely many shapes. For K in the ball of radius D fixed and H>D, each boundary site j has j+v assigned to a different marker n, |v|≤D. Necessarily |m−n|≤2H+D, and j is within D of the perpendicular bisector of m,n. The number of competing n is bounded in terms of d by packing disjoint radius H/2 balls. A slab of width 2D inside a radius H ball contains O_{d,D}(H^{d−1}) lattice points: fix the other coordinates and solve in a coordinate with absolute unit normal component ≥1/√d. Thus r=O(H^{d−1}), h≥c_d H^d and |I+K|≤h+|K|r≤2h for large H. For minimality, some fixed radius A about every site contains a hit to U. Place centers with spacings >2(A+D) on a fixed mesh in the ball of radius H/4; there are Ω(H^d) of them, and for large H each yields a distinct interior hit with disjoint column support. Hence p≥2r. No general dynamical tiling theorem is needed.

## Sharpness without minimality

Take X=Y×(ℤ∪{−∞,+∞}) with the two-end compactification and a free Cantor ℤ-action on Y, and act by its generator times forward translation fixing the two ends. Let e be the clopen projection for nonnegative integers and +∞. Then v=(1−e)+u e has left inverse w=(1−e)+e u⁻¹ and vw=1−1_{Y×{0}}. The row [v,1−vw] is right unimodular but every v+(1−vw)X has left inverse w and cannot have a right inverse, as w is not a unit. Thus rank two occurs even on a free Cantor system. The same construction works with extra product free actions for d>1.
