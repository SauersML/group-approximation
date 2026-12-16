---
rg: 2
id: frankl-boundary-bias-with-constant-proof
kind: route
title: Split on the coordinates in a random order that favours the influential ones, and compare the gain with Talagrand's variance inequality
target: frankl-boundary-bias-with-constant
requires: []
---
Notation. For X in {-1,1}^m let e(X) be the number of edges inside X, and let e(k) be the largest value of e on k-sets (it does not depend on the dimension). For a coordinate i let X_i^± in {-1,1}^(m-1) be the two halves with coordinate i deleted, S the smaller and L the larger one. Put s_i(X) = |S∖L| (for equal sizes the two differences have equal size), b_i(X) = |X_i^+ Δ X_i^-|, the number of boundary edges in direction i, and d_i(X) = |X_i^+| - |X_i^-|. As b_i = |S∖L| + |L∖S| and |d_i| = |L∖S| - |S∖L|,

    2 s_i(X) = b_i(X) - |d_i(X)|.                                            (0)

Logarithms are natural. A coordinate with b_i(A) = 0 has d_i(A) = 0 and is ignored throughout.

Step 0: trees. Let tau(X) = 0 if m = 0 or X is empty, and otherwise tau(X) = max_i [tau(X_i^+) + tau(X_i^-) + s_i(X)]. Then e(k) - e(X) >= tau(X) for |X| = k. Indeed, if the halves have sizes p >= q then e(X) = e(X_i^+) + e(X_i^-) + q - s_i(X), and e(p+q) >= e(p) + e(q) + q, as two nested optimal sets in parallel facets show (initial segments of the binary order are optimal and nested, by the edge-isoperimetric theorem of Harper, Bernstein and Hart); now use induction on m. Since |∂A| = nk - 2e(A) and b(k) = nk - 2e(k),

    |∂A| >= b(k) + 2 tau(A).

So it is enough to prove, for every A and with no condition on its size,

    2 tau(A) >= c min(|A|, 2^n - |A|) - sum_i |d_i(A)|.                        (1)

Let g = 2·1_A - 1, with Fourier coefficients g^(S). Put p_j = sum_{S containing j} g^(S)^2, so b_j(A) = 2^(n-1) p_j and |d_j(A)| = 2^(n-1) |g^({j})|. Put L_j = ln(1/p_j) >= 0 and V = 2 tau(A)/2^(n-1).

Step 1: a fixed order. Let j_1, ..., j_r be distinct coordinates. Split all nodes of depth q - 1 on j_q, and stop after r steps; what is left contributes at least 0. For j = j_q let K = {j_1, ..., j_(q-1)}. The nodes of depth q - 1 are the restrictions A_z, z in {-1,1}^K, with sign functions g_z. The numbers b_j(A_z) add up to b_j(A), and |d_j(A_z)| = 2^(n-1-|K|) |g_z^({j})|. So by (0)

    V >= sum_j ( p_j - E_z |g_z^({j})| ),   the sum over j = j_1, ..., j_r.

Step 2: a random order. Put delta_j = 1/(1 + 2L_j) and s_j = delta_j exp(-L_j/(1+L_j)), so delta_j/e <= s_j <= delta_j <= 1. Let U_j be independent and uniform on [0,1]. Use the coordinates with U_j <= s_j, in increasing order of U_j. V is at least the average of the bound of Step 1 over this choice.

Fix j and condition on U_j = t <= s_j. Every other l lies in K independently, with probability min(t, s_l) <= t. Let w = (g restricted to x_j = 1, minus g restricted to x_j = -1)/2. It is a function of the other coordinates with values in {-1, 0, 1}, w^(S) = g^(S ∪ {j}), and E|w|^a = p_j for all a > 0. Then g_z^({j}) = sum_{S in K} w^(S) z^S, the sum over subsets S of K. By the triangle inequality and Cauchy-Schwarz,

    E |g_z^({j})| <= |g^({j})| + ( sum_{S ≠ ∅} t^|S| w^(S)^2 )^(1/2).

For S ≠ ∅ and t <= delta_j we have t^|S| <= (t/delta_j) delta_j^|S|. The Bonami-Beckner inequality with delta = delta_j gives

    sum_S delta^|S| w^(S)^2 <= (E |w|^(1+delta))^(2/(1+delta)) = p_j^(2/(1+delta)) = p_j^2 exp(2 delta L_j/(1+delta)) = p_j^2 exp(L_j/(1+L_j)),

because delta/(1+delta) = 1/(2+2L_j). With kappa = exp(L_j/(2(1+L_j))) this reads

    E |g_z^({j})| <= |g^({j})| + p_j kappa (t/delta_j)^(1/2).

Integrate over t in [0, s_j]. As kappa (s_j/delta_j)^(1/2) = 1, the last term gives (2/3) s_j p_j. So the mean contribution of j is at least s_j p_j - s_j |g^({j})| - (2/3) s_j p_j = s_j (p_j/3 - |g^({j})|). With 1/(e(1+2L_j)) <= s_j <= 1,

    V >= (1/(3e)) sum_j p_j/(1 + 2L_j) - sum_j |g^({j})|.                       (2)

Step 3: Talagrand's variance inequality with a constant. Let w_j be the function w of Step 2. Each g^(S)^2 with S ≠ ∅ is the sum over j in S of g^(S)^2/|S|, so

    Var g = sum_j sum_{S not containing j} w_j^(S)^2/(|S|+1) = sum_j ∫_0^1 sum_S t^|S| w_j^(S)^2 dt <= sum_j ∫_0^1 p_j^(2/(1+t)) dt,

again by Bonami-Beckner. Now p^(2/(1+t)) = p exp(-L(1-t)/(1+t)) <= p exp(-L(1-t)/2), with L = ln(1/p). So the integral is at most p min(1, 2/L), and this is at most 5p/(1+2L): for L <= 2 because 5/(1+2L) >= 1, for L >= 2 because 2(1+2L) <= 5L. Hence

    Var g <= 5 sum_j p_j/(1 + 2L_j).                                         (3)

Step 4. (2) and (3) give V >= Var(g)/(15e) - sum_j |g^({j})|. With mu = E g, Var g = 1 - mu^2 >= 1 - |mu| = min(|A|, 2^n - |A|)/2^(n-1). Multiplying by 2^(n-1) gives (1).
