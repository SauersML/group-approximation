# Twisted Hankel review and a sharp finite-box variant

No gap found in the main theorem of `check-infinite.md`. The magnetic obstruction has a finite-scale version, sharp up to absolute factors, not obtained just by dropping the little-oh terms.

## Audit

* Multiplier must mean a normalized nonvanishing scalar 2-cocycle. In the twisted algebra write e_x e_y=c(x,y)e_{x+y}. Scalar identities follow from associativity, not symmetry, unitarity or finite order. In particular T_{h+s}^{-1}T_h is close to c(h,s)T_s^{-1}, not the expression with reversed arguments. In the realization H_g H_h has coefficient c(u,g)c(u+g,h)=c(g,h)c(u,g+h), giving the desired twist, not its opposite. Torus characters apply only to untwisted shifts and dephase by actual row and column scalings.
* The graph argument over C(z) works: finite orbit, discrete objective, sums of minimizing subspaces still minimize, Fourier splitting defined over the base. For mean commutator rank D, mean graph displacement is 2D and the invariant minimizing relation is within 2D of the original graph. Converting the relation to an invariant graph costs at most another 2D in subspace distance, hence **K≤2D** in rank. Derivatives of the rational factorization specialize simultaneously off finitely many poles.
* Compress before grading. For prefix filtration F_j, the quotient block is F_j/(F_{j-1}+Z∩F_j), hence M_j/Z_j. The source block is U_j. The compressed diagonal map is filtered; the original conjugated coefficients need not be filtered, but induce the same compressed maps. For the whole array use F_j^P, not an ordering of pairs. Graded image lies in the graded of the image with induced filtration, proving the rank inequality. Fixed projections and sections give surjective precomposition and injective postcomposition on the whole array.
* The stated 33,34,135 are valid: 1+4·8=33 and E|l_j−m|≤2E f_j+o(1), so 3·34+33=135. The realization bound can improve to **rank(I−JR)≤l−m+f**: J injects on ker(I−RJ) and JR fixes its image. The stated 544 and 1090 are safe. The Følner comparison uses one-sided excess only since ranks are nonnegative. If the eventual lower bound on rank J is nonpositive impose nothing.
* Both compactness steps work with fixed inputs. The countable polynomial ring over the countable coefficient field has a proper ideal by finite solvability, and its maximal-ideal residue field embeds over that field into C by choosing a transcendence basis and extending algebraically. In the first step select common individual rank bounds on the finite test by a subsequence. Any finite row/column minor eventually lies in the square; independence of finitely many columns is detected by finitely many rows by finite dimensionality of their coefficient space. In the second step fix dimension on a subsequence and use the unit-ideal witness on minors for the lower bound; H_0=I and inverse products ensure invertibility.
* Useful improvement: if A_0=I, the graded compressed zero coefficient is the graded compressed identity. Its lift is SP for projections P onto U_j, S along Z_j, so ∑ f_j≤2K. More generally add rank(A_0−I), by grading the filtered compressed difference B_0−I. Thus globally K/b≤4a+o(1) and E f_j≤8a+o(1). For a twist with no nonzero finite-dimensional module this forces **m≤8a**: otherwise a positive fraction of blocks have f_j<m uniformly over large boxes, and one of them has bounded Hankel rank by the Hankel mean. Compactify with f≤m−1 and that fixed rank bound to get a contradiction.

## Finite boxes: optimal order of the magnetic obstruction

Write Q_R=[−R,R]^2∩Z², q=c(x,y)/c(y,x) for the positive coordinate directions x,y. Suppose q has infinite multiplicative order. For integers m,R≥1 minimize over T:Q_R→GL_m(C) the **maximum absolute rank defect on all triples g,h,g+h∈Q_R**. Then

    min(R,m)/1784 ≤ inf_T a ≤ min(R,m).

Each fixed patch has vanishing normalized error as dimension grows, but radius comparable to dimension already forbids vanishing error. A generator relation test alone is not a patch test, nor does convergence at each fixed pair imply global uniform approximation.

**Upper bound.** In the twisted algebra let X,Y be the two basic units; XY=qYX. Each basis element is a nonzero scalar multiple of X^i Y^j. Use the same scalars with X=diag(1,q,…,q^{m−1}) and Y the forward cyclic shift. In multiplying two monomials, commuting Y^j past X^{i′} is exact with the prescribed scalar except on the wrap columns, at most min(|j|,m). The generator commutation error has rank one, optimal by determinants. If R<4, the determinant obstruction to exactness gives the claimed lower bound too.

**Flatness lemma.** For any matrix function L on Q_{2r} put l_i=rank[c(u,v)L(u+v)]_{u,v∈Q_i}, 0≤i≤r. If l_0>0 then l_r≥l_0+r. Indeed equality of successive ranks l_i=l_{i+1}=d>0 gives a rank factorization Y_u X_v of the larger array through C^d in which inner columns span and inner rows separate. For each signed generator g define H_g X_v=c(g,v)X_{g+v} on inner columns. These assignments are consistent since after pairing with every inner row they equal c(u,g)Y_{u+g}X_v by associativity. Thus Y_u H_g=c(u,g)Y_{u+g} for inner u. Pairing H_g H_h with inner rows and columns uses only Y_{u+g}X_{h+v} and evaluates the word e_u e_g e_h e_v under the linear map e_z↦L(z). Consequently opposite generators multiply to nonzero scalar identities and the positive generators q-commute. Determinants force q^d=1, impossible.

**Why truncation alone is not enough.** A torus of side n with uncorrected boundaries pays order mr/n per site for support radius r. For m≫R this swamps the desired lower bound. Instead fold across the seams with matrix weights. Only boundedly many wrap labels occur, so rank errors can be paid once, not per coefficient or Hankel entry.

**Wrapped pencil.** Set r=⌊R/4⌋≥1, n=2r, B=[0,n)^2∩Z², b=n². Write [z] for reduction to B. Use C,R_t as in the note. For k∈Q_n, h∈B, write p=[k+h], d=k+h−p and define α(k,h) by

    e_k e_h=α(k,h)e_p e_d.

Let W_k send fiber h to p by α(k,h)T_d, and A_k=C W_k C^{-1}. In particular rank(A_0−I)≤ba by the test at zero. For t∈B put s_h=[h+t]−h. The block shift E_t from h to [h+t] with weight c(h,s_h)T_{s_h}^{−1} differs from C^{-1}R_t C by rank at most ba.

Compare first applying E_t and then W_k with the reverse order from h. Denote s=s_h, p=[h+k], s′=s_p, d_1=h+s+k−[h+s+k], d_2=h+k−p. Thus s′+d_1=d_2+s. The two weights are

    c(h,s)α(k,h+s)T_{d_1}T_s^{-1},     α(k,h)c(p,s′)T_{s′}^{−1}T_{d_2}.

Their scalar prefactors multiplied respectively by c(s′,d_1) and c(d_2,s) agree by expanding e_k e_h e_s. Multiplying on the left by T_{s′} and on the right by T_s now shows rank difference at most 2a by the two product tests. Every input lies in Q_n and every sum in Q_{2n}⊆Q_R. For fixed h,t, up to a common scalar the error depends only on (s′,d_1), since d_2 is determined. Per coordinate s′=s allows three wraps d_1∈{−n,0,n}, and the other possible s′ differs by ±n and allows at most two since d_2 is also a wrap. Thus at most 25 patterns. The intersection of their kernels in the single source fiber has codimension at most 50a and works for all k, despite different target fibers. Summing over fibers and replacing E_t costs at most 52ba in commutator rank for the entire generic pencil. The graph argument gives K≤104ba.

**Wrapped Hankel.** Take P=Q_r. The array [c(u,v)W_{u+v}] has rank at most bm+16ba. Compare to [W_u W_v], which factors through bm dimensions. Group input indices (v,h) by intermediate site p=[v+h] and wrap d=v+h−p, output indices (u,w) by p=[w−u] and d′=u+p−w. Only matching sites interact. Expanding e_u e_v e_h shows that the difference block is

    α(u,p)α(v,h)(c(d′,d)T_{d′+d}−T_{d′}T_d).

The scalar splits into row and column factors. For fixed p each of d,d′ has at most two possibilities per coordinate: v+h ranges in [−r,n−1+r] of integer length 2n, and u+p in an interval of integer length n+1. Thus at most 16 wrap pairs per site, each whole rectangle of rank at most a. Conjugating the whole array does not change its rank.

Now differentiate, compress, grade and dephase as in the reviewed proof, obtaining L_j with

    E_j l_r(j)≤m+16a,     E_j f_j≤2K/b+a≤209a,

where f_j=rank(I−L_j(0)). Flatness gives l_r(j)≥m−f_j+r·1_{f_j<m}. Thus r(1−209a/m)≤225a. Since R≤7r, R≤1575a+209Ra/m (automatic when the parenthesis is negative), giving min(R,m)≤1784a.
