# Finite magnetic boxes: seam audit, rectangles and exact-order obstruction

No gap found in `hankel-review.md` or the compression it imports from `check-infinite.md`. The 25-pattern estimate works but is unnecessary. Charge half of each seam error to the source and half to the destination. Below is a self-contained variant with constant **221** (not claimed optimal), valid also at roots of unity. A simpler non-optimized choice at the end already cuts 1784 to 411.

## Statement

Let c be a normalized nonvanishing complex scalar 2-cocycle on Z². Write e_z for its twisted basis, e_u e_v=c(u,v)e_{u+v}. For standard generators x,y put q=c(x,y)/c(y,x), and N=ord(q), possibly infinite. Define

    Λ = {integer d≥0 : q^d=1},   δ = dist(m,Λ).

Thus Λ=N·Z_{≥0} at finite order and Λ={0} otherwise. On the integer rectangle [−R_x,R_x]×[−R_y,R_y], let a_* be the least possible maximum **absolute** rank of T_g T_h−c(g,h)T_{g+h} on all triples inside the rectangle, for T valued in GL_m(C). Put R=min(R_x,R_y). For nonnegative integer radii and m≥1,

    min(R,δ)/221 ≤ a_* ≤ min(R,δ_down,2δ_up) ≤ 2 min(R,δ),

where δ_down, δ_up are distances to the nearest allowed dimension weakly below and above m (missing distance = infinity). Exactness for R≥1 is equivalent to q^m=1. The long side cannot affect order of magnitude. For sequences of varying radii, dimensions and twists, the normalized optimum tends to zero iff min(R,δ)/m tends to zero.

## Upper bounds and arithmetic

Each e_(i,j) is a nonzero scalar times e_x^i e_y^j, including for negative exponents. Use precisely those scalars with X=diag(1,q,…,q^{m−1}) and Y the forward cyclic shift. In a product of ordered monomials the only reordering is Y^j X^{i′}=q^(−ji′) X^{i′} Y^j off the wrap columns: at most min(m,|j|) exceptions, including for negative j. Choose the shift direction to be the short side (swap generators and invert q if necessary). This gives exactness in every allowed positive dimension, and on any zero-width rectangle. Conversely exactness on even the unit square gives invertible q-commuting matrices by comparing (x,y) and (y,x); determinants give q^m=1. Thus a≥1 for any defect bound when R,δ are positive.

For δ_down take the direct sum of the exact smaller action and arbitrary invertible matrices on leftover coordinates. For δ_up take the exact larger **monomial** action of dimension m+δ_up above. Retain m coordinate lines. For each g complete the partial monomial bijection between retained lines to any invertible monomial matrix on them, preserving surviving coefficients. On a retained input the product test is exact if both the original h image and the original g+h image are retained. Each failure set has at most δ_up columns. This proves the 2δ_up bound without assuming an invertible principal submatrix. A lower bound based on m mod N alone would fail for m=N−1 and N large.

There is no small-divisor threshold. Two different phases on the same invertible matrix differ by full rank however close they are. The optimal integer is even constant on each exact finite order: conjugate primitive roots by a cyclotomic field automorphism extended to C (extend via a transcendence basis and algebraic closure), and gauge away the scalar choices of ordered monomials. This preserves all ranks. The same argument identifies transcendental phases with one another, not arbitrary algebraic non-roots with transcendental ones; the bounds need no such identification. Even q arbitrarily near a primitive m-th root can have δ=m. Conversely high order alone is not enough if m is close to a multiple.

## A flat Hankel step

Write Q_i=[−i,i]²∩Z². For L:Q_{2r}→Mat_m over any extension field of C, put

    l_i=rank [c(u,v)L(u+v)]_{u,v∈Q_i},   0≤i≤r.

If two successive ranks coincide at d, then d∈Λ. This is automatic at d=0. Otherwise factor the larger array as Y_u X_v through a d-dimensional space. Inner columns span and inner rows separate by rank d of their intersection array. For a signed generator g prescribe H_g X_v=c(g,v)X_{g+v} on inner columns. Pairing with any inner row gives c(u,g)Y_{u+g}X_v by associativity; this kills all relations among inner columns, proves well-definedness and yields Y_u H_g=c(u,g)Y_{u+g}. Now Y_u H_g H_h X_v evaluates e_u e_g e_h e_v under e_z↦L(z), since both shifted indices u+g and h+v lie in the larger array. It is **not** necessary to apply the prescription to an outer column. Opposite generators therefore multiply to nonzero scalar identities, and H_x H_y=q H_y H_x. Determinants give q^d=1.

Consequently, with loss F=m−l_0≥0 and growth G=l_r−l_0≥0, for any λ≥1,

    min(λr,δ) ≤ F+λG.                                      (1)

If no plateau occurs then G≥r by integrality. Otherwise a plateau d≤m gives δ≤m−d≤F, and a plateau d>m gives δ≤d−m≤G. Zero blocks are covered without conditioning on a good event. The coefficient of F need not be λ.

## Seam calculation

Restrict to the inscribed square Q_R. Suppose r≥1, n≥4r and n+2r−1≤R (the final choice is n=8r). Write B=[0,n)^2∩Z², b=n², [·] for reduction, M=⊕_{h∈B} C^m, R_t the unweighted shifts and C=diag(T_h). For k∈Q_{2r}, p=[h+k], d=h+k−p, set

    e_k e_h=α(k,h)e_p e_d,     V_0=I,   V_d=T_d for d≠0,
    W_k : h→p with weight α(k,h)V_d,     A_k=C W_k C^{-1}.

Here V is only a wrap weight; T_0 is never changed in product tests. In particular A_0=I. Every wrap coordinate is 0 or ±n. Set s_h=[h+t]−h for fixed t∈B. The shift E_t:h→[h+t] with weight c(h,s_h)T_{s_h}^{−1} differs from C^{-1}R_t C in rank ≤ba, where a is the given maximum defect. Indeed multiply the block difference by T_{h+s_h} on the left and T_{s_h} on the right. The order c(h,s_h), not its reverse, matters.

Starting from h, put s=s_h, p=[h+k], s′=s_p, w=p+s′, d_2=h+k−p, d_1=h+s+k−w. Then z=s′+d_1=d_2+s=h+s+k−p. The commutator W_k E_t−E_t W_k has (w,h) block

    β V_{d_1} T_s^{-1} − γ T_{s′}^{−1} V_{d_2},
    β=c(h,s)α(k,h+s),   γ=α(k,h)c(p,s′).

Expanding e_k e_h e_s in the two orders gives β c(s′,d_1)=γ c(d_2,s), both against e_w e_z. Thus the block is exactly

    T_{s′}^{−1} [ β (T_{s′} V_{d_1}−c(s′,d_1)T_z)
                   −γ (V_{d_2} T_s−c(d_2,s)T_z) ] T_s^{-1}.

Both parenthesized errors have rank ≤a, zero for their respective zero wraps. All arguments are legal: h+s and p belong to B, so |z|_∞≤n−1+2r; no 2n radius is needed. The phase cancellation uses neither periodicity nor symmetry of c.

Take the pencil ∑ z_k W_k over the rational function field in independent variables (unrelated to the index z above). For the second error, **fix the source h**: s and the right factor are fixed, and the common kernel costs at most a per possible nonzero d_2. For the first, **fix the destination w**: p=[w−t] and s′ are fixed, and the common image span costs at most a per possible nonzero d_1. Varying scalars and opposite-side factors are harmless. For a uniform h, in each coordinate there is the zero choice and one further wrap if h lies within the two boundary strips of width 2r. The strips are disjoint. The same count for w uses [w−k]=h+s, hence reversed wrap sign. Independence of coordinates gives mean number of choices including zero (1+4r/n)^2. Summing over source and destination fibers separately, then replacing E_t at cost 2ba, gives for A=∑ z_k A_k

    rank[A,R_t] ≤ 2(1+4r/n)^2 ba = D.                         (2)

This avoids a simultaneous kernel for pairs of wraps. The original 25 count is also valid at n=2r: fixed h,t leaves at most two s′ per coordinate; s′=s allows three d_1, a change by ±n permits at most two because d_2=d_1+s′−s. Its kernel argument needs the scalar identity just proved.

## Whole Hankel cost

For P=Q_r compare [c(u,v)W_{u+v}] with [W_u W_v], of rank at most bm. Group columns (v,h) by p=[v+h], d=v+h−p, rows (u,w) by p=[w−u], d′=u+p−w. Only equal p interact. Associativity of e_u e_v e_h gives the difference

    α(u,p)α(v,h) (c(d′,d)V_{d′+d}−V_{d′}V_d).

Each fixed p,d′,d rectangle therefore has the rank of the single matrix in parentheses, not the number of entries times that rank. The sum d′+d=u+v+h−w is a legal wrap of size at most n+2r−1. A zero wrap on either side costs nothing. For two nonzero wraps the cost is ≤a plus another a if d′=−d, since rank(T_0−I)≤a by invertibility and the zero test.

At fixed p the two wrap sets are negatives of one another (replace u by −v). Each has size k_p, the product over coordinates of 1 plus the indicator of p lying in either boundary strip of width r. The charge at p is at most [(k_p−1)^2+(k_p−1)]a. Averaging and conjugating gives

    rank[c(u,v)A_{u+v}] ≤ bm + ba [(1+6r/n)^2−(1+2r/n)^2].    (3)

In particular the two opposite nonzero wraps must not be silently declared exact just because V_0=I. The unmodified T_0 version in the reviewed note instead pays for every wrap pair and separately for A_0−I, also valid.

## Passing from one pencil to all coefficients

Work throughout over the rational function field; no specialization or compactness is needed. On M⊕M take the graph of A and the finite orbit under R_t⊕R_t. For subspaces use distance dim U+dim V−2dim(U∩V). Mean displacement of this graph is at most 2D by (2). Mean distance to the orbit has a largest minimizer: values are discrete, and minimizers are closed under sums by submodularity (intersection dimension with each fixed subspace is supermodular). The largest minimizer is invariant, hence its distance to the graph equals its objective, at most 2D. Split this relation by Fourier characters of the **ordinary** torus. Take a section over its projected domain in each block and extend arbitrarily to a block diagonal map B(z). Distance from the relation to this graph is domain deficiency plus vertical dimension, bounded by its distance to the original graph since intersection with that graph injects into the domain. Triangle inequality and the graph distance formula give K=rank(A−B(z))≤2D.

Factor A−B(z)=XY through K dimensions, put U=ker Y and Z=im X. Formal differentiation gives (A_k−B_k)U⊂Z simultaneously, B_k=∂_k B(z) block diagonal. Filter M by ordered prefixes of Fourier blocks M_j of dimension m, U by intersection and M/Z by quotient. Their graded pieces are U_j⊂M_j and M_j/Z_j where U_j,Z_j are the leading spaces of U,Z. Thus ∑codim U_j+∑dim Z_j≤2K. Compress the whole array (3) on U^P modulo Z^P. It equals the compression with B_{u+v} in place of A_{u+v}, so is filtered by the **same prefix in every copy**. Its graded rank cannot increase: the graded image is contained in the graded of the image with induced filtration. The j-th array is [c(u,v)L_j(u+v)] where L_j(k) is the restriction of B_k on M_j to U_j, modulo Z_j, lifted by fixed surjective precomposition from M_j and injective postcomposition into M_j. These lifts preserve rank. No dephasing is needed for a rank-only conclusion; alternatively the character factor splits into row and column scalars.

At zero the compressed map is the compressed identity, so l_0(j)≥m−codim U_j−dim Z_j. This step would not follow merely from the uncompressed A_0 having full rank: an arbitrary map can lose rank upon grading. It follows here because A_0=I. Consequently

    E F ≤ 4D/b,    E G ≤ 4D/b + [(1+6r/n)^2−(1+2r/n)^2]a.

For n=8r these bounds are 18a and (18+3/2)a. Taking λ=10 in (1) yields min(10r,δ)≤213a. Choose r=floor((R+1)/10); then R≤10r+8. If r=0 the unit-square test suffices, and in all other cases with δ,R positive, a≥1 absorbs the remaining 8. This proves 221.

A shorter option dispenses with strip averages: n=2r, R≥4r. Each source and destination has ≤8 nonzero wrap choices, so D≤18ba. At each p at most three nonzero wraps occur on each side (the coordinate interval contains at most two representatives of each residue); the Hankel excess is ≤12ba. Formula (1) with λ=4 gives 72+4·84=408; rounding adds 3. The earlier n≥4r condition was only for disjoint strips in (2), not the algebra.

## Limits of the argument

A generator-only test cannot yield the growing lower bound: one cyclic seam gives rank one unless q^m=1. Discarding the seams instead of wrapping incurs a boundary cost proportional to m, uncontrolled when m≫R. Counting separate coefficient errors or independent product-test errors per Hankel entry also fails: low-rank errors need not have common kernels or images. The two directional seam charges and scalar rectangle factorization are what make the bottleneck independent of the number of coefficients. Finally a plateau is only evidence for an **allowed dimension**, not a contradiction at finite order. The proof needs both initial loss and subsequent growth; averaging the final ranks alone could hide a mixture of allowed dimensions on opposite sides of m. No sharp numerical constant or exact integer optimum beyond the zero/nonzero criterion is asserted.
