# Clean decomposition audit: passes over every field

Let X be nonempty compact zero-dimensional Hausdorff with a free minimal action T of ℤ^d, d≥1. In LC(X,k)⋊ℤ^d over any field each a is the sum of an idempotent and a unit. No commutation claim. If a²=a use e=1−a: (a−e)²=1 even in characteristic two. Otherwise c=a²−a≠0.

Use finitely supported orbit columns: u^v sends δ_j to δ_{j+v}, f acts by f(T^j x). Column zero as x varies detects every coefficient in the convention ∑u^v f_v. Conversely any translation-covariant family of uniformly bounded propagation with locally constant entries of column zero comes from this formula. Take radius R≥1 bounding Euclidean propagation of a; c has radius ≤2R. A nonzero coefficient of c is nonzero on a nonempty clopen set. By minimality and compactness finitely many translates cover X, so some fixed A suffices to find a nonzero c-column within A of each lattice site in each orbit.

Choose clopen markers separated by ≥H and covering to distance <H: a finite clopen cover exists whose members individually miss all their shifts at nonzero distances <H by freeness and compactness. Starting empty, add each member minus all shifts of current markers at distances <H including zero. Assign sites to nearest markers breaking ties lexicographically on marker coordinates, a translation-invariant rule. Each tile I around m contains the lattice ball of radius H/3 and lies in the radius H ball about m. Markers within 2H determine its shape.

Let W span δ_j in I whose closed radius R neighborhood is not contained in I. Uniformly r=dim W=O_{d,R}(H^{d−1}): each such j has a neighbor within R assigned to another marker n, so j is within R of their bisector and |n−m|≤2H+R. Packing disjoint open balls of radius H/2 bounds the number of those n by a constant for H>R. For each slab fix all but one coordinate where the unit normal has magnitude ≥1/√d; only boundedly many last coordinates occur per choice, even for oblique ties.

Let D be the square compression of a to I. Choose mesh points in the radius H/4 ball centered at m on m plus an integer grid of fixed spacing >2A+4R. There are Ω(H^d) and each supplies a nonzero c-column within A. For sufficiently large H the radius 4R neighborhoods of these selected sites lie in I. Thus on those columns C=D(D−1) agrees with c (both steps stay inside), and their C-images have disjoint supports avoiding W+DW: within radius 2R of each selected site there is no boundary site even within a further R. Take U spanned by r selected sites. We have (U+DU)∩W=0, C injective modulo W+DW, and a−D vanishes on U.

Choose an isomorphism l:U→W and set P(u)=Du−l(u), Q(u)=u−P(u). Check input independence separately: u+P(v)=0 implies u+Dv=l(v), hence l(v)=0 by the first support condition and v=u=0. Consequently P,Q give a direct sum by the invertible change u=P(u)+Q(u). Prescribe eP=P, eQ=0 on that sum. Then

    (D−e)(u+P(v))=l(u)+Cv−(D−1)l(v).

Reduction modulo W+DW forces v=0 for a kernel vector, then u=0. Thus D−e is injective there.

At an intermediate stage let S be the current domain, L=(D−e)S its image, of equal dimension. If S is proper choose z outside S∪L: if S=L this is immediate, otherwise sum one vector in each difference. At least one of Dz,(D−1)z is outside L because their difference is z. Set ez=0 or z respectively, preserving idempotence and injectivity on S⊕kz. Iterate to full dimension. No generic scalars are needed even over F₂. The resulting B=D−e is invertible with B⁻¹W=U since Bu=l(u). Empty W causes no problem.

Choose all data once per finite clopen type recording relative shape, D and selected columns (fixed relative mesh and lexicographic choices). Finiteness follows from bounded radii and finite coefficient images by compactness. Direct sums D,e,B⁻¹ belong to the crossed product by the orbit criterion, since tile membership at zero is found by bounded search. Globally N=a−D only has boundary input columns and its outputs land in boundary spaces of destination tiles by symmetry of the radius ball. Hence NB⁻¹N=0. Both inverse identities follow for

    (a−e)⁻¹ = B⁻¹−B⁻¹NB⁻¹.

This needs no global finite-dimensionality, rank comparison across different tiles, or inversion in a completion.
