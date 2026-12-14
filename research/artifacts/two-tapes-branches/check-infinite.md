# Unrestricted twisted abelian repair via local pencils and Hankel ranks

**Theorem.** For every countable abelian group G, every normalized complex nonzero scalar multiplier c, and every T:G→GL_m(C) with uniform absolute rank defect a against c, there is an exact c-projective action H on W and J:C^m→W with dimension discrepancy, nullity and uniform intertwining rank all O(a), absolute constants. No finite-range or torsion assumption. The target need not be semisimple. The finite-image assertion of `rank-amenable.md` for finite-range maps still needs its separate proof. This argument uses `sign-stability.md`'s median and differentiation, **not** its character-atom count: count a whole Hankel matrix after common compression instead. Only the *pencil support* is local, while the graph median still averages over all shifts of a large torus.

## Local pencil

Fix finite S containing 0 in G. Work in a finitely generated subgroup containing S, written Z^r ⊕ F with F finite. For large n let B=[0,n)^r × F with integer coordinates, viewed both as a subset and as a finite abelian group mod n of size b. Use R_t for its untwisted shifts on M=C^B ⊗ C^m, and C=diag(T_h) on B. For k∈S use the **truncated** shift L_k:e_h↦c(k,h)e_{k+h} if k+h∈B, zero otherwise (identity on matrix fibers). Write A_k=C L_k C^{-1}. Then

    rank(A_k−R_k⊗T_k) ≤ ba+o(b)

uniformly on S, with m,S fixed as n grows. Indeed the interior block is c(k,h)T_{k+h}T_h^{-1}. Here R alone denotes the scalar-coordinate shift when writing tensor products.

For *every* t∈B put t_h=(h+t mod n)−h computed in the original group. Then C^{-1} R_t C differs by rank ≤ba from the block shift E_t having blocks c(h,t_h)T_{t_h}^{-1} from h to h+t mod n, by the product test at (h,t_h). For fixed t, outside o(b) columns h, simultaneously for every k∈S both h and h+t mod n stay inside B after adding k. Hence t_{h+k}=t_h. On those columns E_t commutes with L_k, by

    c(h,t_h)c(k,h+t_h)=c(k,h)c(k+h,t_h).

The boundary estimate is uniform in t by bijectivity. Thus for independent variables z_k the **single** pencil A=∑ z_k A_k satisfies rank[A,R_t] ≤ 2ba+o(b) for every t; the o(b) includes the m factor. No loss from summing over k except a boundary union taken *before* choosing n.

Apply the invariant graph median for the finite doubled shift group as in `sign-stability.md`, over C(z). It gives a matrix B(z) commuting with the shifts within rank K≤8ba+o(b) of A (overloading B in this paragraph only). Factor A−B(z)=XY through K dimensions. Differentiation and specialization at a regular point give block diagonal B_k=∂_k B(z) in the Fourier decomposition M=⊕_j M_j (j∈dual B, each M_j=C^m), and common U=ker Y, Z=im X of codimension and dimension respectively ≤K with (A_k−B_k)U⊂Z for **all** k. In particular rank(A_k−B_k)≤2K.

Use the leading spaces U_j,Z_j of U,Z in any fixed ordering of Fourier blocks, with the intersection filtration on subspaces and quotient filtration on quotients. Define D_{j,k} by projecting M_j onto U_j, applying B_k on this block, passing to M_j/Z_j and taking a section to M_j; fix the projections and sections independently of k. The total extra cost is ≤2K per k, so for L_j(k)=j(k)^{-1}D_{j,k} (j(k) the eigenvalue of R_k) we have

    E_j rank(L_j(k)−T_k) ≤ 33a+o(1)   (k∈S).

## The Hankel budget

Fix finite P containing 0, P+P⊂S. Consider the block matrix [c(u,v) A_{u+v}]_{u,v∈P}. Before diagonal conjugation its entries are restrictions to B of the full twisted left shift products L_u^full L_v^full. Thus the matrix factors through fibers on P+B, hence has rank at most m|P+B|=bm+o(b). Intermediate points outside B are allowed in this factorization.

Compress the entire matrix on U^P modulo Z^P. Exactly the same matrix results with B_{u+v} instead of A_{u+v}. Now take associated gradeds **by j simultaneously in every row and column**. A filtered linear map has associated graded rank at most its original rank. The j-th piece is precisely the array of compressed (B_{u+v})|_{M_j}, and the fixed projection/section preserve its rank. Dephasing by j(u+v)^{-1} is just row and column scaling. Consequently

    E_j rank [c(u,v)L_j(u+v)]_{u,v∈P} ≤ m+o(1).

No exception is paid |P| times: compression is exact before grading. This is why individual translation estimates suffice on S even though direct summation over S of their errors would fail.

## From a finite average to exact modules and uniform comparison

If a=0 take T itself. Fix any nonempty finite test Y⊂G. Take P containing 0 and Y, S=P+P. For each j let l_j be its displayed Hankel rank, f_j=rank(L_j(0)−I), t_j=E_{k∈Y}rank(L_j(k)−T_k). Then l_j≥m−f_j; also E f_j≤34a+o(1) by the test at zero. Thus E(|l_j−m|+f_j+t_j)≤135a+o(1). Choose n large then a j with this sum ≤136a.

Exhaust G by these P with Y fixed. The selected functions have a global counterpart L:G→Mat_m with *infinite* Hankel rank l≤m+136a, rank(L(0)−I)≤136a and E_{k∈Y}rank(L(k)−T_k)≤136a. Indeed pass to a subsequence with the same upper rank bounds on Y individually (finite choices). All these upper bounds and the global Hankel rank bound are countably many polynomial minor equations finitely solvable by the exhaustion. Apply fixed-input polynomial compactness as in `rank-amenable.md`: coefficients generate a countable field, the ideal is proper, a maximal-ideal quotient is countable and embeds over that field into C. No topology or boundedness of T is required.

Let W be the span of columns X_v w=(c(u,v)L(u+v)w)_{u∈G}, w∈C^m. Then dim W=l, since independence of finitely many columns is witnessed on finitely many coordinates. Define (H_g f)(u)=c(u,g) f(u+g). The cocycle identity gives H_g X_v=c(g,v)X_{g+v}, and H_gH_h=c(g,h)H_{g+h}. Thus W is invariant and this action is invertible. For J=X_0 and R=evaluation at 0 one has R H_g J=L(g). In particular |l−m|, nullity J and rank(I−RJ) are ≤136a. Moreover rank(I−JR)≤l−m+2 rank(I−RJ) by restriction to J ker(I−RJ). Therefore for r_g=rank(H_gJ−JT_g),

    r_g ≤ rank(I−JR)+rank(L(g)−T_g),   E_{g∈Y} r_g ≤ 544a.

To obtain uniform comparison fix any finite test X and choose Y Følner for X, |(g+Y)∖Y|/|Y|≤a/m for g∈X (m>0). Since r_g≤r_{g+h}+r_h+a by the original test and invertibility, averaging in h∈Y and using r≤m gives r_g≤1090a on X. Exhaust X, pass to a fixed target dimension and use polynomial compactness again, imposing H_0=I, all twisted product equations, comparison upper ranks, and the lower rank of J via a linear combination of minors equal to 1. This proves the theorem.

## Audit of rank-amenable.md and limitations

I found no counterexample to the stated finite-range result. The centered period box uses only one product test per corner; positive and negative wraps split into two subset products even with torsion lifts because free exponents add exactly. Central diagonalization in compactness and the subsequent algebraic-subgroup trimming are valid: the nontrivial coordinates of the connected central closure form a sum of whole central weight spaces, so the discard commutes with the full action. In balancing the infinite type orbits one only sums over finitely many supported source types. In the iterated-mean argument, for fixed b and fixed t the inner mean of tv is the original arrow mean by left invariance; a good sample exists even if a mean is not countably additive since the cost has finite range. The comparison transfer to new fibers uses L R_{t_i}^{-1} on the target side and L R_{t_j}^{-1} on the source, as required. No Fubini step is implicit.

**Additional corollary.** In the ordinary countable solvable theorem it suffices for T restricted to [G,G] to have finite range (or be within rank b of such a map, at cost O_d(a+b)); the resulting repair need not have finite image. Indeed use the original finite-range theorem on N=[G,G] so the balancing and finite-image normal representation are unchanged. Ignore requirements of finite choices for the section matrices and samples: the sample objective for the outer choice might have infinitely many real values under an invariant mean, so choose within η of the infimum and use arbitrarily small η (or the argument below). At each orbit the sample values have pairwise distances in {0,…,m_O}; for fixed sample value the mean distance is real. If d(i)+d(j)>0 one may pick within twice that bound since the average is ≤d(i)+d(j); if d(i)+d(j)=0 the samples have mean pair distance zero and some ball of distance zero has mass one. Indeed some singleton value has mass >1/2 by the mean pair bound; any mass outside would force positive mean pair distance. Then apply the unrestricted twisted abelian theorem at the stabilizer loops and finish as in the note. The same sampling qualification applies to the unrestricted iterated-mean version below.

The new theorem does not by itself give unrestricted solvable repair: a nonsemisimple normal action need not allow equivariant sections of median relations, nor a decomposition as a sum of simples. It does give the iterated-invariant-mean version for unrestricted twisted abelian inputs via the initial sample correction (insert c(x,y) in F_x(y)); use the preceding doubled-bound and zero-mass argument for the sample choice, not an assumption that sample *means* are integer-valued. For finite subgroup bases, the boundary terms above are identically zero. For general G the proof uses commutativity to have scalar Fourier blocks on the wrapping torus, not any assertion that T or c descends to that torus.
