---
rg: 2
id: lattice-edge-stability-linear-in-dimension-proof
kind: route
title: A random point of the set has almost independent coordinates, each almost uniform on an interval; Pinsker's inequality loses only what the problem allows
target: lattice-edge-stability-linear-in-dimension
requires: []
---
## 0. Notation and two simple facts

S is a finite nonempty subset of Z^d, d >= 2, N = |S|, a = N^(1/d), A = N^((d-1)/d) = a^(d-1), ε the excess: |∂S| = (1+ε)2dA. Put x = d sqrt(ε). Logarithms are natural. U_T is the uniform distribution on a finite set T, and TV is the total variation distance, TV(P,Q) = sum (P-Q)^+.

p_i is the number of points of the projection of S that forgets coordinate i. P_i is the number of edges of ∂S in direction i. Each line in direction i that meets S contains at least two edges of ∂S, so P_i = 2p_i + e_i with e_i >= 0. Write p_i = A exp(s_i). Then

    sum_i exp(s_i) <= d(1+ε).                                                       (1)

(F1) For finite nonempty sets S, T: 1 - TV(U_S,U_T) = |S∩T|/max(|S|,|T|). If TV(U_S,U_T) <= τ <= 1/2, then |S Δ T| <= 2τ|S|.

Proof. The first part is sum over S∩T of min(1/|S|,1/|T|). If |T| >= |S|, then |T| <= |S|/(1-τ) and |S Δ T| <= |S| + |T| - 2(1-τ)|T| = |S| - (1-2τ)|T| <= 2τ|S|. If |T| < |S|, then |S Δ T| <= |S| + |T| - 2(1-τ)|S| <= 2τ|S|. ∎

(F2) For product distributions, TV(⊗P_i, ⊗Q_i) <= sum_i TV(P_i,Q_i).

## 1. Entropy

Let X = (X_1,...,X_d) be uniform on S, so H(X) = ln N. X_{-i} is X without coordinate i. It lives on p_i points, so w_i := ln p_i - H(X_{-i}) >= 0. Let

    D = H(X) - sum_i H(X_i | X_{-i}).

For every order of the coordinates the chain rule gives D = sum_i I(X_i ; later coordinates | earlier coordinates). So D >= 0; and with i in the first place, I_i := I(X_i ; X_{-i}) <= D.

As H(X_i | X_{-i}) = ln N - H(X_{-i}), we get D = sum_i H(X_{-i}) - (d-1) ln N = sum_i ln p_i - sum_i w_i - (d-1) ln N = sum_i s_i - sum_i w_i. By (1), sum_i s_i <= sum_i (exp(s_i) - 1) <= dε. Hence

    0 <= D + sum_i w_i = sum_i s_i <= dε.                                             (2)

(This contains the Loomis-Whitney inequality sum_i s_i >= 0.) Let μ_i be the distribution of X_i.

**Almost independent.** The divergence of U_S from ⊗μ_i is sum_i H(X_i) - H(X) = sum_{i>=2} I(X_i ; X_1,...,X_{i-1}) <= sum_{i>=2} I_i <= (d-1)D <= d²ε. (D is the dual total correlation and the divergence is the total correlation of X; this inequality between them is Lemma 4.13 of T. Austin, https://arxiv.org/abs/1809.10272v4.) By Pinsker's inequality

    TV(U_S, ⊗μ_i) <= x/sqrt 2.                                                       (3)

**Almost uniform marginals.** Let f_i(t) be the number of points of S with x_i = t. Then f_i <= p_i and μ_i(t) = f_i(t)/N. Put v_i = E ln(p_i/f_i(X_i)) >= 0. Since H(X_i) = ln N - E ln f_i(X_i) and H(X_i) = I_i + H(X_i | X_{-i}) = I_i + ln N - H(X_{-i}), we have v_i = I_i + w_i. So by (2)

    sum_i v_i <= dD + sum_i w_i <= d²ε = x².                                         (4)

## 2. Proof of Theorem 1

If x >= 1/8, let C be one point of S; then |S Δ C| < |S| <= 8x|S|. From now on x < 1/8, so d²ε < 1/64, dε < 1/128, and v_i < 1/64 for all i.

**Size of the projections.** By (1) and (2), sum_i (exp(s_i) - 1 - s_i) <= dε. The function φ(s) = exp(s) - 1 - s is >= s²/2 for s >= 0 and >= s²/2 - |s|³/6 >= s²/3 for -1 <= s <= 0, and it is > 1/3 for s < -1. So all s_i >= -1 and

    sum_i s_i² <= 3dε,   sum_i |s_i| <= sqrt(3) x,   exp(s_i) >= exp(-sqrt(3/128)) > 0.85.    (5)

By (2) and the inequality between the means, sum_i p_i >= dA. So sum_i e_i = |∂S| - 2 sum_i p_i <= 2dεA < A/64, and e_i < p_i/(64 * 0.85) < 0.02 p_i for each i.

**An interval for each coordinate.** Fix i and drop the index. Let T = {t : f(t) >= 3p/4}. By Markov's inequality P(X_i not in T) <= v/ln(4/3) <= 3.48v < 0.06. So T is not empty; let J be the smallest interval of Z that contains T, and l = |J|.

|f(t+1) - f(t)| is at most the number of edges of ∂S in direction i between the layers t and t+1. So the total variation of f is at most P_i = 2p + e. Let t0 in J have f(t0) = y < 3p/4. There are points of T on both sides of t0, so the variation is at least 3p/4 + 2(3p/4 - y) + 3p/4 = 3p - 2y. Hence y >= p/2 - e/2 >= 0.49p. So f >= 0.49p on all of J.

Let g = 1 - f/p on J. Since ln(p/f) >= g, v >= sum_J (f/N) ln(p/f) >= 0.49 G with G := (p/N) sum_J g; so G <= 2.05v. Also l p/N = μ_i(J) + G. This gives

    1 - 3.48v <= l p/N <= 1 + 2.05v,   so   |ln(l p/N)| <= 3.8v.                       (6)

Moreover TV(μ_i, U_J) = sum_J (1/l - p/N + (p/N)g)^+. If l p/N >= 1 this is at most G. If l p/N < 1, all terms are nonnegative and the sum is 1 - μ_i(J) <= 3.48v. In both cases

    TV(μ_i, U_J) <= 3.5v.                                                            (7)

**The box and the cube.** Let J_i, l_i be the intervals and lengths found, and R = J_1 x ... x J_d. As N/p_i = a exp(-s_i), (6) says ln(l_i/a) = -s_i + λ_i with |λ_i| <= 3.8v_i. By (4) and (5)

    sum_i |ln(l_i/a)| <= sqrt(3) x + 3.8x².

Let c be a median of l_1,...,l_d that is one of these numbers, and let C be a cube of side c each of whose sides contains J_i or is contained in J_i. Then

    1 - TV(U_R,U_C) = |R∩C|/max(|R|,|C|) >= prod_i min(l_i,c)/max(l_i,c) = exp(-sum_i |ln(l_i/c)|) >= 1 - sum_i |ln(l_i/a)|,

because a median ln c minimises sum_i |ln l_i - z| over all real z. Adding (3), (F2) with (7), and this,

    TV(U_S,U_C) <= x/sqrt 2 + 3.5x² + sqrt(3) x + 3.8x² <= (2.44 + 7.3/8) x <= 3.4x < 1/2,

and (F1) gives |S Δ C| <= 6.8x|S| <= 8 d sqrt(ε) |S|. ∎

## 3. Proof of Theorem 2

|S| = a^d (1+φ)^h. The boundary has 2|S|/l edges for each side of length l, so |∂S| = 2h|S|(1/a + 1/b), and with u = sqrt(1+φ), |S|^(1/d) = au,

    1 + ε = (1/2)(u + 1/u),   ε = (u-1)²/(2u) <= φ²/8,      as 1 <= u <= 1 + φ/2.

Let C be a cube of side c and q = (1+φ)^h.
- c <= a: |S Δ C| >= |S| - a^d = |S|(1 - 1/q).
- c >= b: |S Δ C| >= b^d - |S| = |S|(q-1) >= |S|(1 - 1/q).
- a <= c <= b: |S∩C| <= a^h c^h. With z = (c/a)^h: |S Δ C| >= a^d (q + z² - 2z) >= a^d (q-1) = |S|(1 - 1/q).

Finally q >= 1 + hφ and hφ <= 1, so 1 - 1/q >= hφ/(1+hφ) >= hφ/2 >= (h/2) sqrt(8ε) = (d/sqrt 2) sqrt(ε). ∎

For Conjecture 21 of the paper cited on the claim page (|S Δ C| <= c' sqrt(dε)|S|): it would give d/sqrt 2 <= c' sqrt(d), that is d <= 2c'². The numbers a, b can be taken integral for every rational φ. In the same way the sets S_m of Section 4 would give c_d <= c' sqrt(d), that is 2d <= c'² for even d and 2(d-1) <= c'² for odd d.

## 4. Proof of Theorem 3

d is fixed; O(.) may depend on d. Let h = floor(d/2).

**Upper bound.** It is enough to treat small ε: for ε >= ε_0(d) take K_d >= 1/ε_0 and one point as C. By (2), prod_i p_i = N^(d-1) exp(sum s_i) <= N^(d-1) exp(dε), so N >= (1-2ε)(prod_i p_i)^(1/(d-1)). By Corollary 3 of Ellis, Friedgut, Kindler and Yehudayoff there are finite sets B_i in Z such that B = B_1 x ... x B_d has |S Δ B| = O(ε)N. Then TV(U_S,U_B) = O(ε), since max(|S|,|B|) - |S∩B| <= |S Δ B|. Taking marginals, TV(μ_i,U_{B_i}) = O(ε). By (7) and (4), TV(μ_i,U_{J_i}) = O(ε). So TV(U_{B_i},U_{J_i}) = O(ε), by (F2) TV(U_B,U_R) = O(ε), and TV(U_S,U_R) = O(ε). By (F1), |S Δ R| = O(ε)N: here Pinsker's inequality is not used, and the loss (3) disappears.

Write l_i = a exp(t_i), t_i = -s_i + λ_i, λ_i = O(ε). As φ(s) >= s²/2 - |s|³/6 near 0, sum_i s_i² <= 2dε + O(ε^(3/2)), and the same holds for sum_i t_i². Take C as in Section 2, with side a exp(ρ), ρ a median of the t_i. All exponents are O(sqrt ε), so

    |R Δ C| = |R| + |C| - 2|R∩C| = N[exp(sum t_i) + exp(dρ) - 2 exp(sum min(t_i,ρ))]
            = N[ sum_i |t_i - ρ| + O(ε) ],

because t + ρ - 2min(t,ρ) = |t - ρ|. The sum of |t_i - ρ| for a median ρ is the sum of the h largest t_i minus the sum of the h smallest, at most sqrt(2h) (sum t_i²)^(1/2) <= sqrt(2h * 2dε) + O(ε) = c_d sqrt(ε) + O(ε). ∎

**The constant is attained.** Let S = S_m, a = m(m+1), and t = ln((m+1)/m). The sides are a exp(-t) (h times), a exp(t) (h times), and a (d - 2h times); |S| = a^d. So

    ε = (1/d)(h exp(t) + h exp(-t) + d - 2h) - 1 = (h/d)((m+1)/m + m/(m+1) - 2) = h/(d m(m+1)).

Let C be a cube of side a exp(ρ). If ρ >= t, then |S Δ C| >= |S|(exp(dt) - 1) >= dt|S|. If ρ <= -t, then |S Δ C| >= |S|(1 - exp(-dt)) = |S|(dt - O(t²)). If |ρ| <= t, then |S∩C| <= |S| exp(sum_i min(t_i,ρ)) and, as above, |S Δ C| >= |S|( sum_i |t_i - ρ| - O(t²) ) = |S|( 2ht + (d-2h)|ρ| - O(t²) ). In all cases |S Δ C| >= |S|(2ht - O(t²)). Since t ~ 1/m and sqrt(ε) ~ sqrt(h/d)/m, the quotient min_C |S Δ C|/(sqrt(ε)|S|) has lower limit at least 2h sqrt(d/h) = sqrt(4dh) = c_d. With the upper bound the limit is c_d. ∎

## 5. The continuous form

Let E in R^d be measurable, 0 < |E| < infinity, with perimeter P(E) = sum_i P_i(E) finite, where P_i(E) is the integral over the lines in direction i of the number of (essential) boundary points of E on the line. (This is the l^1 perimeter, by the slicing theorem for sets of finite perimeter.) For η > 0 and a shift z of the lattice ηZ^d let E_η be the union of the cells of side η whose centre lies in E; for almost every shift these are finitely many.

- For a uniformly random shift, the mean of |E_η Δ E| is the mean of |{y in E : y+u not in E}| + |{y not in E : y+u in E}| over u in a cell centred at 0; it tends to 0 with η.
- Along a line of lattice points, the number of changes between E and its complement is at most the number of essential boundary points of E on that line, for almost every shift. So the mean of P(E_η) is at most P(E).

Let m(η) be the first mean. By Markov's inequality |E_η Δ E| > sqrt(m(η)) has probability at most sqrt(m(η)) -> 0, while P(E_η) <= (1+κ)P(E) has probability at least κ/(1+κ) for each κ > 0. So for small η one shift has both properties, and letting κ -> 0 slowly we get shifts with |E_η Δ E| -> 0 and limsup P(E_η) <= P(E). Up to scaling, E_η is a finite subset of Z^d with |∂S| in place of the perimeter, so Theorem 1 gives cubes C_η with |E_η Δ C_η| <= 8d sqrt(ε_η)|E_η| and limsup ε_η <= ε. If 8d sqrt(ε) >= 1, a small cube that lies in E for more than half of its volume proves the claim. Otherwise the volumes of the C_η stay between two positive constants and |C_η ∩ E| stays bounded below, so the cubes stay in a bounded region, and a subsequence converges to a cube C with |E Δ C| <= 8d sqrt(ε)|E|.

Let C' be the cube of volume |E| with the same centre as C. Then |C Δ C'| = ||C| - |E|| <= |E Δ C|, so |E Δ C'| <= 16 d sqrt(ε)|E|. ∎

## 6. Remark: what Corollary 3 gives without Section 1

This remark was added after the review and is not used above. K denotes absolute constants. Let δ = 72 d³ ε and suppose that dδ is smaller than a suitable absolute constant.

As in Section 4, Corollary 3 (with its constant 36 d³) gives a box B = B_1 x ... x B_d of finite sets with |S Δ B| <= δN. The Loomis-Whitney inequality (sum s_i >= 0) and (1) give (5) as before, so sum |s_i| <= sqrt(3) d sqrt(ε). Put r_i = p_i |B_i|/N. Since |S∩B| <= p_i |B_i|, each r_i >= 1 - δ; and prod r_i = |B| prod p_i / N^d <= (1+δ) exp(dε). Hence sum |ln r_i| <= K dδ, that is ln(|B_i|/a) = -s_i + κ_i with sum |κ_i| <= K dδ.

The B_i are almost intervals. The marginals satisfy TV(μ_i,U_{B_i}) <= Kδ, and r_i is close to 1, so f_i >= 3p_i/4 on B_i outside at most Kδ|B_i| points. The variation argument of Section 2 gives an interval J_i with f_i >= 0.49 p_i on J_i that contains all points with f_i >= 3p_i/4. Every point of J_i outside B_i costs at least 0.4/|B_i| in TV(μ_i,U_{B_i}), so |J_i Δ B_i| <= Kδ|B_i|. Comparing the box of the J_i with a cube as in Section 2,

    |S Δ C| <= K (d sqrt(ε) + dδ) |S| <= K (d sqrt(ε) + d^4 ε) |S|.

For ε <= d^(-6) the second term is at most the first. For all ε, the trivial bound |S Δ C| <= |S| covers the case that d^4 ε is not small, and in both cases |S Δ C| <= K d² sqrt(ε) |S|. The errors κ_i are added up over d coordinates here; Section 1 avoids this by (4).
