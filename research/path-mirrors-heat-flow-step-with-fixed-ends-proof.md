---
rg: 2
id: path-mirrors-heat-flow-step-with-fixed-ends-proof
kind: route
title: Solve the linear equation by a heat flow on the corners of the path, with no flux through the ends
target: path-mirrors-heat-flow-step-with-fixed-ends
requires: []
---
C, c > 0 depend only on m and J. ||.||_* stands for ||.|| or ||.||_2, in statements that hold for both; ||xy||_* <= ||x|| ||y||_* is used throughout. O_*(r) is a term of ||.||_*-norm at most C r. For families z = (z_0,...,z_m) in M_d^{m+1} put |z|_* = max_j ||z_j||_*, and |z|_oo for the operator norm.

**1. The defect.** Let T be a path tuple with def(T) <= h' <= 2h. For 0 <= j <= m let h_j = (T_jT_{j+1})^2 and X_j = -i log h_j, self-adjoint, with ||X_j||_* comparable to ||[T_j,T_{j+1}]||_*. Since T_jh_jT_j = h_j^* and T_{j+1}h_jT_{j+1} = h_j^*,

(1.1) X_j anticommutes with T_j and with T_{j+1}.

On M_d let, with T = T_j and S = T_{j+1},

F_j(z) = ( z - TzT - SzS + (TSzST + STzTS)/2 )/4.

F_j is self-adjoint for the inner product tr(y^*x), maps self-adjoint matrices to self-adjoint matrices, ||F_j(z)||_* <= ||z||_*, F_j(X_j) = X_j by (1.1), and, since T and S commute up to h',

(1.2) F_jF_j = F_j + O(h'), and TF_j(z)T = -F_j(z) + O_*(h'||z||_*), SF_j(z)S = -F_j(z) + O_*(h'||z||_*).

**2. The heat flow.** Let n_j be the number of neighbours of j in the path 0 - 1 - ... - m, so n_j is 1 or 2, and

(Lz)_j = 2n_jz_j - 2 sum_{i ~ j} F_jF_iz_i.

*(a)* |e^{-tL}z|_* <= |z|_*, because the off-diagonal part of row j has norm at most 2n_j for |.|_*.

*(b)* L is self-adjoint for <y,z> = sum_j tr(y_j^*z_j). If T has double gap k', with k'^2 >= C h', then <Lz,z> >= c k'^2 <z,z>. *Proof.* By (1.2), ||z_j||_2^2 >= ||F_jz_j||_2^2 + ||z_j - F_jz_j||_2^2 - C h'||z_j||_2^2. So

<Lz,z> = sum_{i ~ j, i<j} 2( ||z_i||_2^2 + ||z_j||_2^2 - 2Re<F_iz_i,F_jz_j> ) >= sum_{i ~ j, i<j} 2||F_iz_i - F_jz_j||_2^2 + c sum_j ||z_j - F_jz_j||_2^2 - C h'<z,z>.

Let q^2 be the sum of the first two terms on the right. All F_jz_j are within Cq of y = F_0z_0, and all z_j are within Cq of y. By (1.2), ||T_jy + yT_j||_2 <= C(q + h'|z|_2) for 0 <= j <= m+1. By the gap for s = -1, k'||y||_2 <= C(q + h'|z|_2), so k'|z|_2 <= C(q + h'|z|_2), which gives the assertion.

**3. One step.** Let T have double gap k' = k/2 and def(T) <= h' <= 2h. Let X = (X_j), t_0 = C_1k^-2 log(1/h), y_t = e^{-tL}X and z = int_0^{t_0} y_t dt. Then z_j is self-adjoint, Lz = X - y_{t_0}, |z|_* <= t_0|X|_*, and by (b), |y_{t_0}|_2 <= h^2|X|_2 for suitable C_1. The operator 1 - F_j maps X_j to 0 and row j of the off-diagonal part of L to an operator of norm at most C h'. So by Duhamel's formula ||(1-F_j)y_{t,j}||_* <= C h'|X|_*, and

(3.1) z_j = F_jz_j + O_*(t_0h'|X|_*).

Put v_0 = v_{m+1} = 0, u_j = z_{j-1} - z_j and v_j = (u_j - T_ju_jT_j)/2 for 1 <= j <= m. As T_jv_jT_j = -v_j, the unitary T'_j = exp(iv_j)T_j is a reflection. T'_0 = T_0 and T'_{m+1} = T_{m+1}. By (3.1) and (1.2), applied at the corners j-1 and j, which both contain the mirror j, v_j = u_j + O_*(t_0h'|X|_*).

*The new defect.* Write T = T_j, S = T_{j+1}, A = v_j, B = v_{j+1}. Then

(T'_jT'_{j+1})^2 = exp(iA) exp(iTBT) exp(iTSAST) exp(iTSTBTST) h_j.

Here TSAST = -SAS + O_*(h'||A||_*) and TSTBTST = SBS + O_*(h'||B||_*) = -B + O_*(h'||B||_*). So

X'_j = X_j + (A - SAS) - (B - TBT) + R_j, ||R_j||_* <= C(h' + |v|_oo)|v|_* + C|X|_oo(|X|_* + |v|_*).

Since A anticommutes with T and B with S, A - SAS = 2F_j(A) + O_*(h'||A||_*) and B - TBT = 2F_j(B) + O_*(h'||B||_*). So up to errors of the same kind X'_j - X_j is 2F_j(v_j - v_{j+1}). For 1 <= j <= m-1 this is 2F_j(z_{j-1} - 2z_j + z_{j+1}); for j = 0 it is -2F_0(z_0 - z_1); for j = m it is 2F_m(z_{m-1} - z_m). By (3.1) in all cases it is -(Lz)_j up to C t_0h'|X|_*. As |v|_* <= C t_0|X|_*, |X|_oo <= C h and h' <= 2h, we get X'_j = (y_{t_0})_j + error,

|X'|_2 <= ( h^2 + C k^-4 h log(1/h)^2 )|X|_2 <= h^(1/2)|X|_2/2, |X'|_oo <= |X|_oo + C k^-4h^2 log(1/h)^2 <= |X|_oo + h^(5/4),

||T'_j - T_j|| <= C k^-2 h log(1/h).

**4. Conclusion.** Do 2J+2 steps. The total change is at most C k^-2h log(1/h) <= k/C. A change of each T_j by at most r in operator norm changes ||T_jx - sxT_j||_2 by at most 2r||x - e_s(x)||_2 (for s = 1 replace x by x - tr x). So the double gap stays at least k/2 and step 3 applies each time. The operator norms |X|_oo grow by a factor at most 1 + C h^(1/4), so def stays at most 2h, and def_2 is at most h^J at the end. This proves 1. If d <= 1/h, go on: by 1 with J = 4, def <= d^(1/2)def_2 <= h^3; repeat with h^3 in place of h, and so on. The gap stays at least k/4, since all changes together are at most C k^-2 h log(1/h) <= k/C, the hypotheses hold with k/4 in place of k and h^3 in place of h (for C large), and the T_j converge in operator norm. The ends never change. This proves 2. QED
