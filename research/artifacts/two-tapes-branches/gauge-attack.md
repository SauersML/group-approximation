# Referee report: graph balancing gives mixed rank/HS unitarization

**Verdict.** The expansion/contraction argument works. Approximate balancing follows by minimizing an elementary bounded-below potential. No condition numbers enter, and one can avoid selecting an anchor.

## Precise result

Let G be finite with uniform averages, T_g in GL_n(C), and |a(h,g)|=1. Write tr=Tr/n, r=rank/n, and use normalized Schatten norms. Put

    δ(h,g)=r(T_h T_g−a(h,g)T_hg),    ε=E_{h,g} δ(h,g).

There are one L in GL_n(C), matrices C_g of operator norm at most 2 and unitaries U_g (the polar factors of D_g=L T_g L^{-1}) with

    E_g [r(D_g−C_g) + ||C_g−U_g||_1] ≤ 70 ε,
    E_{h,g} ||U_h U_g−a(h,g)U_hg||_1 ≤ 1266 ε.

Both conclusions hold with normalized HS **squared** replacing the trace norm, with constants 70 and 2532 respectively. Thus the original matrices are close after one similarity in the *sum* of a rank-small and an HS-small perturbation. The phases need not satisfy a cocycle identity until the exact-representation step below.

## 1. Simultaneous approximate balance

For X=L T_g R^{-1} put J(X)=(I+X*X)^{-1}, K(X)=X J(X) X*=I−(I+XX*)^{-1}. These are the diagonal blocks of the graph projection; tr J+tr K=1. Bars denote averages over g. For any η>0 one can arrange

    ||bar J−I/2||_1 ≤ η,    ||bar K−I/2||_1 ≤ η.

Indeed minimize approximately, over independent invertible L,R, the finite potential

    F = E_g [ tr log(I+X*X) − n^{-1} log |det X| ] ≥ log 2

by the scalar inequality s+s^{-1}≥2. Along L→exp(tH)L for a Hermitian contraction H the first derivative is tr H(2 bar K−I), evaluated at the current point. The second derivative is 4 E tr H(I−K)H K in [0,4] by differentiating the inverse. Along R→exp(tH)R we have X→X exp(−tH); the derivatives are tr H(2 bar J−I) and 4 E tr H J H(I−J), with the same bound. At a point less than η²/2 above the infimum neither imbalance can exceed η: take H minus the sign of that imbalance and step t=η/2. This would decrease F by more than η²/2. An attained minimum is not needed.

A rank change r(A−B)=d changes either J or K by trace norm at most 2d: the Gram difference has rank at most 2dn, inversion preserves this bound, and the difference of positive contractions has operator norm at most one. Phases change neither block.

## 2. No cancellation in the bottom sectors

Fix h. Write D_h=V S W* by SVD, with positive diagonal S. Set Y_g=W* X_g, Z_g=S Y_g=V*D_h X_g. Then J(Y_g)=J(X_g), and the averages of K(Y_g), K(Z_g) are within η and η+2δ_h of I/2 in trace norm, where δ_h=E_g δ(h,g). This follows by unitary covariance and D_h X_g agreeing with a(h,g)X_hg up to rank δ(h,g).

Write P=1_{S>1}, Q=1_{S<1}. Insert B_g=max(S,I)Y_g. In the first step J decreases in Loewner order, since B*B≥Y*Y; in the second J increases. In the first step the compression of K to I−P decreases: the corresponding rows of B and Y agree and J decreases. In the second step the compression to I−Q increases for the same reason. Thus, suppressing subscripts,

    ||J(B)−J(Y)||_1 = tr(K(B)−K(Y))
                   ≤ tr P(K(B)−K(Y)) ≤ tr P(K(Z)−K(Y)),
    ||J(Z)−J(B)||_1 = tr(K(B)−K(Z))
                   ≤ tr Q(K(B)−K(Z)) ≤ tr Q(K(Y)−K(Z)).

Only compressed inequalities are used, not positivity of the whole K difference. Sum, then average **before** estimating the signed trace against P−Q. This gives

    E_g ||J(D_h X_g)−J(X_g)||_1 ≤ 2η+2δ_h,
    E_g ||J(X_hg)−J(X_g)||_1 ≤ 2η+4δ_h.

Since g and hg are independent uniform when h,g are, Jensen and top balance imply

    β := E_g b(X_g) ≤ 3η+4ε,    b(A):=||J(A)−I/2||_1.

## 3. Back to one similarity, clipping, and products

For singular values s_i, b(A) is the mean of (1/2)tanh |log s_i|, hence invariant under inversion and unit phases. The following two bounds avoid multiplying an uncontrolled HS perturbation by an unbounded factor:

    |b(A)−b(B)| ≤ r(A−B),   b(AB) ≤ 2[b(A)+b(B)].

For the first, at any t>0 each of the two fractions s_i>exp(t) and s_i<exp(−t) changes by at most r(A−B), by restricting to the kernel of A−B and using min-max. For the second, the upper tail of AB at exp(2t) is bounded by the sum of upper tails for A and B at exp(t): restrict to the good right singular subspace for B intersected with the inverse image under B of the good subspace for A. Apply the same argument to B^{-1}A^{-1} for the lower tail. Integrate the two-tail fractions against (1/2)sech²(t)dt, substituting 2t in the product bound and using sech²(2t)≤sech²(t).

Now D_h agrees with a(h,g) X_hg X_g^{-1} up to rank δ(h,g). Averaging over both indices gives E_h b(D_h)≤ε+4β≤21ε with η=ε/3. If ε=0, instead use the invariant inner product E_g T_g* T_g directly (take its positive square root for L).

In the SVD of D_g replace singular values above 2 by 1 to get C_g, and all by 1 to get U_g. The cost r(D_g−C_g)+||C_g−U_g||_1 is the mean of min(1,|s−1|), bounded by (10/3)b(D_g): for 0<s≤2 the ratio is 2(1+s²)/(s+1)≤10/3 by continuity at 1, and for s>2 use monotonicity. Also ||C_g−U_g||_op≤1. Write ρ_g=r(D_g−C_g), e_g=||C_g−U_g||_1. Then

    ||U_h U_g−a(h,g)U_hg||_1
      ≤ e_h + 2e_g + e_hg + 6[δ(h,g)+ρ_h+ρ_g+ρ_hg].

Indeed the intermediate C-product defect has operator norm ≤6 and the displayed rank bound by telescoping with D. Average to obtain 6ε+18·70ε=1266ε. The final unitary defect has operator norm ≤2, giving the stated HS² bound.

## 4. Exact multiplier and central character

Suppose a is a normalized U(1) 2-cocycle. Here is a self-contained flexible-dimension HS rounding. Let d=E_{h,g}||U_h U_g−a(h,g)U_hg||_2². On ℓ²(G)⊗C^n take the twisted left regular action λ_h|g⟩=a(h,g)|hg⟩ (identity on the auxiliary factor), and the isometry A v=|G|^{-1/2} Σ_g |g⟩⊗U_g* v. In this paragraph use Hilbert-Schmidt squared divided by n even on rectangular and ambient matrices. Then E_h ||λ_h A−A U_h||_2²=d by examining the hg coordinate. For P=AA*, M=E_h λ_h P λ_h*, the cocycle makes M commute with every λ_h. Also ||M−P||_2²≤4d by Jensen and telescoping the projections. Q=1_{[1/2,1]}(M) minimizes HS distance to M among projections (diagonalize M), so ||Q−P||_2²≤16d. Consequently m=rank Q satisfies |m−n|≤16dn and

    E_h ||(λ_h|_{ran Q}) QA − QA U_h||_2² ≤ d,
    ||QA−A||_2² ≤ 16d.

If desired replace QA by a maximal-rank partial isometry B into ran Q by SVD (fill missing directions up to min(m,n)); ||B−QA||_2²≤tr(I−A*QA)≤16d since (1−s)²≤1−s². This yields an O(d) mean squared intertwiner error by triangle/Cauchy-Schwarz. The representation on ran Q has exactly multiplier a. Equivalently on the associated central extension with product (z,h)(w,g)=(zw a(h,g),hg), use (z,h)↦z λ_h|_{ran Q}; the central character is exact without any loss depending on the center order. One may use only the subgroup of phases generated by a. This need not be finite, but the construction uses only finite G.

For ordinary maps on an extension H with a specified central subgroup Z, exact covariance T_{zx}=χ(z)T_x for a unitary character passes to polar factors. In the ordinary regular construction λ_z A=χ(z)A; hence M and Q are supported on that isotypic space. More generally if E_{z,x} r(T_{zx}−χ(z)T_x)=κ, the same clipping estimate gives E_{z,x}||U_{zx}−χ(z)U_x||_2²=O(κ+ε). Indeed use the rank bound κ on average plus the two clipping ranks and operator bound 4 on the clipped difference. Project A onto the χ-space by E_z conjugate(χ(z)) λ_z, losing O(κ+ε) in HS². Equivalently compress M by that central projection before rounding: its squared distance to P is O(d+κ+ε) since P differs from its compression by that order in HS². These arguments use averages over the center expressly, not an assumption that a small subset is well tested by uniform H×H sampling.

## 5. Limits and counterexamples to stronger readings

* Uniform mean product error does not force any designated central element value to survive rounding, even if T_z itself is scalar. On C_2×C_N let T_z=−1 at the nonidentity element of the first factor and T_x=1 elsewhere. Error ≤3/(2N), but every representation with z acting as −I has coefficients antisymmetric under x→zx, far on average from the constant family. Likewise no uniform-in-h conclusion follows from mean hypotheses alone.
* Without invertibility or an average near-full-rank hypothesis take T_g=0. If mean normalized nullity is ν, first complete each matrix to an invertible one at rank cost equal to its nullity, changing mean product error by ≤3ν. If T_e=I and inverse pairs are well tested this suffices; T_e=I alone does not (zero elsewhere).
* Arbitrary nonunit scalar multipliers require rescaling. For an exact C^× cocycle put c_h=exp(E_g log|a(h,g)|); the cocycle gives |a(h,g)|=c_h c_g/c_hg. Apply the theorem to T_h/c_h. Without this, even a scalar coboundary with T_h=2I off the identity has zero projective defect and cannot be made near unitary by conjugation. For arbitrary pairwise phases not assumed cocyclic the mixed and HS estimates stand, but no exact representation with that same multiplier exists unless it satisfies the cocycle identity.
* Raw HS without clipping can fail: on C_N change just one nonidentity scalar from 1 to N. Rank product error ≤3/N but mean squared distance to unitaries grows. Flexible dimension can also be necessary: compress a large irreducible twisted Weyl representation on C_q² of dimension q to dimension q−1 by deleting a row and column, then complete each compression to an invertible matrix with rank change ≤1. Product errors are ≤4/(q−1) by telescoping; exact representations of that multiplier have dimension divisible by q by taking determinants of the primitive-phase commutation relation. Neither trace-norm nor HS rounding is rank rounding.
