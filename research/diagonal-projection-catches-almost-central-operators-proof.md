---
rg: 2
id: diagonal-projection-catches-almost-central-operators-proof
kind: route
title: The killed heat flow dominates all almost central projections by one projection of small trace, and Marcus-Spielman-Srivastava selection then finds the diagonal projection
target: diagonal-projection-catches-almost-central-operators
requires: [mss-isotropic-vector-partition]
---
**1. The semigroup.** Write L = D + F with D x = sum_j (2x - T_j x T_j^* - T_j^* x T_j) and F x = f x + x f. For self-adjoint x,

(1.1) <L x, x> = sum_j ||[T_j,x]||_2^2 + 2 ||x f||_2^2.

e^{-tD} is e^{-2nt} times the exponential of t times a sum of maps Ad(unitary), and e^{-tF} x = e^{-tf} x e^{-tf}. Both are positive maps and do not increase the element 1. By the Trotter formula e^{-tL} is a positive map with 0 <= h_t <= 1. L is self-adjoint and positive on L^2(M_d,tr).

**2. One projection dominates all almost central projections.** Let q be the spectral projection of h_t for [1/2,1]. Then tr q <= 4 ||h_t||_2^2 <= 4 c K^-2. Let r be a projection with <L r, r> <= a tr r. Since 1 - e^{-tL} <= tL as operators,

(1 - t a) tr r <= <e^{-tL} r, r> = tr( r e^{-tL}(r) ) <= tr( r h_t ),

because r <= 1 and e^{-tL} is positive. As 1 - h_t >= (1/2)(1-q), this gives

(2.1) ||r(1-q)||_2^2 = tr( r(1-q) ) <= 2 t a tr r.

**3. Selection.** Let v_i = q xi_i in q C^d; then sum v_i v_i^* = q. Let s = c_1 / K with a small absolute constant c_1 to be fixed. Call i big if ||v_i||^2 > s. The number of big indices is at most rank(q)/s <= 4 c K^-1 d / c_1 <= d/K if c <= c_1/4. Replace each big v_i by several equal multiples v_i / p^(1/2) (p copies, p large enough that the norms squared are at most s); the sum over all vectors is still q. We select subsets S_0, S_1, ..., of this family, with S_0 everything, such that the sum A_j over S_j satisfies A_j >= a_j q with a_0 = 1 and

a_{j+1} = a_j ( 1/2 - (2s/a_j)^(1/2) - s/a_j ).

Given S_j, the vectors A_j^{-1/2} v are isotropic in q C^d with norms squared at most s/a_j. The partition theorem splits S_j into two parts whose sums are both at least a_{j+1} q. Let S_{j+1} be the part that contains fewer of the indices that are not big. After log_2 K steps the number of such indices is at most d/K. As long as a_j >= 2^{-j-1}, which holds inductively, the product of the correction factors is at least 1 - sum_{j < log_2 K} C (s 2^{j+1})^(1/2) >= 1 - C' (s K)^(1/2) >= 1/2 if c_1 is small. So the final a is at least 1/(2K).

Let e_1 be the projection onto the span of the xi_i with i big or i in the final set. The sum of v_i v_i^* over those i is at least the selected sum (all copies of a big v_i together give v_i v_i^*), hence

(3.1) q e_1 q >= (1/(2K)) q, tr e_1 <= 2/K.

Put e = the projection onto the span of the basis vectors in f or e_1; so e >= f, e >= e_1 and tr e <= tr f + 2/K.

**4. Projections.** Let r be a projection with <L r, r> <= a tr r where a = 1/(64 t K). By (2.1) ||r(1-q)||_2^2 <= (1/(32K)) tr r, and ||r q||_2^2 >= (1 - 1/(32K)) tr r. By (3.1) ||r q e_1||_2^2 = tr(r q e_1 q r) >= (1/(2K)) ||r q||_2^2. So

||r e_1||_2 >= ||r q e_1||_2 - ||r (1-q)||_2 >= ( (0.96/2)^(1/2) - (1/32)^(1/2) ) K^(-1/2) (tr r)^(1/2) >= (1/2) K^(-1/2) (tr r)^(1/2).

Hence every projection r satisfies <L r, r> >= a tr r or 4K ||r e||_2^2 >= tr r. By (1.1), f <= e, and 4 K a = 1/(16 t) <= 1, in all cases

(4.1) sum_j ||[T_j,r]||_2^2 + 3 ||r e||_2^2 >= a tr r.

**5. From projections to self-adjoint elements.** For positive y, z in M_d with spectral decompositions y = sum a_i p_i, z = sum b_j q_j,

int_0^infinity || 1_{(s,inf)}(y) - 1_{(s,inf)}(z) ||_2^2 ds = sum_{i,j} |a_i - b_j| tr(p_i q_j),

since for each pair the integrand is 1 when s lies between a_i and b_j and 0 otherwise. Let x be self-adjoint and T one of the T_j. Apply this to y = x^2 and z = T x^2 T^*, which have eigenvalues of the form a_i = u_i^2 and b_j = u_j^2 with the u's the absolute values of eigenvalues of x. As |u^2 - v^2| = |u-v| (u+v), Cauchy-Schwarz gives

(5.1) int_0^infinity ||[T, r_s]||_2^2 ds <= || |x| - T|x|T^* ||_2 * 2 ||x||_2 <= 2 ||[T,x]||_2 ||x||_2, r_s := 1_{(s,inf)}(x^2).

The last step uses || |x| - |z| ||_2 <= ||x - z||_2 for self-adjoint x, z, which follows from ||x-z||_2^2 = sum |l_i - m_j|^2 tr(p_i q_j) and | |l| - |m| | <= |l - m|. Moreover int ||r_s e||_2^2 ds = tr(x^2 e) = ||x e||_2^2 and int tr r_s ds = ||x||_2^2. Integrating (4.1) over s,

2 sum_j ||[T_j,x]||_2 ||x||_2 + 3 ||x e||_2^2 >= a ||x||_2^2.

If max_j ||[T_j,x]||_2 + ||x e||_2 = m ||x||_2 with m <= 1, then (2n+3) m >= a = 1/(64 t K). If m > 1 there is nothing to prove. QED
