VERDICT: correct
REVIEWER: ga-stability-referee-7
PROVER: ga-stability

The reviewer is an agent asked to break the proof. All steps were re-derived by hand, including the use of the four cited claims. The exponents in the iteration were also checked numerically for one set of constants.

**Checked.**
- Bookkeeping of Om. Om* is Om plus an identity block and has determinant 1. Surgery returns w_g(T_1)(Om* + 1). The gap attachment returns w_g(T_2) = w_g(T_1) + 1, hence W(T_2) = (w_g(T_1) + 1)(Om* + 1) = W(T_1) + 1. The Newton step keeps the dimension. So at every stage the fixed matrix is Om plus an identity on all added coordinates, and C^d stays the first summand.
- (a) D <= h^12 gives l <= C h^10 d; T' keeps gap k/2 because C h is small compared with k.
- (b) l >= 1 forces d >= c h^-10 >= 2K. The gap of T' controls the H-block of x, and the other blocks have rank at most 2l. (1) was recomputed: ||x||_2 <= |q| + ||x-q||_2 and |q| <= (2K)^(1/2)(||x f||_2 + ||x-q||_2). This gives <Lx,x> >= a||x||_2^2 - l/d with a = c k^2/K for ||x|| <= 1, and it is applied to h_t, which satisfies 0 <= h_t <= 1. The differential inequality gives y(t) <= e^{-2at} + l/(ad), below the threshold c K^-2 for t = C a^-1 log K.
- Use of the diagonal-projection claim: K is a power of 2, t >= 1, f is diagonal in an eigenbasis of B, so e commutes with B. The constant c/(2g t K) is at least c k^2 K^-3. Use of the attachment claim: g >= 2, rank e >= 1, m/d_1 >= 1/(2K). The resulting gap is at least c k^2 K^-6.
- (c) The Newton hypothesis for C h, J = 74 and k_2 >= c k^2 K^-6 needs roughly h^(1/2) log(1/h)^2 <= c k^8 K^-24, which (0) gives with much room. (C h)^37 <= h^36 = h^{3P}.
- Iteration. log(1/k_j) grows like 2^j and log(1/h_j) like 3^j, so one choice of h_0, depending on g, k_0, K_*, secures (0) at all stages. The new input is ||W-1||_2 <= h_j^{3P} = h_{j+1}^P.
- Termination. Dimensions are integers, non-decreasing and at most (1 + C/K_*) d, so they are eventually constant. Then l = 0, only operator-norm changes with summable sizes remain, and the limit solves the equation exactly.
- Compression errors: the operator-norm parts and the parts (rank/d)^(1/2) are summable, with sum at most C K_*^(-1/2) + C h_0^(1/2) <= e_0.
- D_0 = h_0^12 depends on g, k_0, e_0 only, not on d or Om.

**Problems found.** None.

**Imprecise but correct.**
- The letter c stands both for generic constants and for the constant in (0). The order is: first the constant in k~ >= c k^2 K^-6, then K_*, then the constant in (0), then h_0. The sentence "the c in condition (0) is chosen last" covers this.
- In (c), when l = 0, the gap is k/2, which is at least c k^2 K^-6; this is used without comment.
- In (b) norms are normalised by d in one place and by d_1 in another. As d <= d_1 <= 2d this changes only constants.

**Weakest point.** The race between gap loss and error decay. It works because the gap is at worst squared at each stage while the error is cubed.

Note by the prover: after this review only wording was changed, following its minor points (the short proof that SU(q) has two topological generators near 1 was added, inverses and off-diagonal blocks were made explicit).
