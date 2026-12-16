---
rg: 2
id: filiform-qi-sheets-kept-by-averaging-three-layers
kind: route
title: The averaged derivative on a sheet almost commutes with the shear; three layers then force its coefficients to be almost constant, with a gain of a power at every scale, and the errors sum up
target: filiform-qi-keep-only-the-abelian-ideal
requires:
  - qi-kept-subgroups-contain-rank-one-directions
  - qi-two-speed-limits-give-conservation-laws
  - abelian-by-line-cone-first-deformation-qi-invariant
---
Notation of the target. `|.|` on `V` is the Euclidean norm for the basis `Y_i`. We write `a = X`, `a^x = exp(xX)`. Every element is `z = exp(y) a^x` with `y` in `V`, and `exp(y) a^x exp(w) = exp(y + e^(xN) w) a^x`. `C` stands for constants that depend only on `s` and on the constants of `f`; they may grow from line to line. They never depend on a base point. "For `L` large" means `L >= L_0`, where `L_0` depends only on the same data.

## 1. Preparations

**Smoothing.** We may replace `f` by a smooth map whose derivative in the left invariant frames is bounded by `C`. First we make `f` a Borel map: cut `G` into countably many Borel sets of diameter at most 1, and on each of them give `f` the value at one of its points. Write `f(z) = exp(c(z)) a^(u(z))`, take a smooth function `chi >= 0` with compact support and integral 1 on `G`, and let `u~(z)`, `c~(z)` be the integrals of `u(zg)`, `c(zg)` against `chi(g) dg`. For `g` in the support, `u(zg) - u(z)` and `e^(-u(z)N)(c(zg) - c(z))` are bounded, since `f(z)^-1 f(zg)` is. So `u~ - u` and `e^(-uN)(c~ - c)` are bounded, and the derivatives of `u~` and of `c~` in left invariant directions, the latter multiplied by `e^(-uN)`, are bounded too, because the derivative can be moved to `chi` and constants integrate to 0. So `exp(c~) a^(u~)` has the desired properties.

**Base points.** For `z_0` in `G` the map `z -> f(z_0)^-1 f(z_0 z)` has the same constants as `f` and sends 1 to 1. We call it `f` seen from `z_0`. For a map with `f(1) = 1` we write `c(x,y)` and `u(x,y)` for `c` and `u` at `exp(y) a^x`. Then `c(0,0) = 0`, `u(0,0) = 0`. If `D_y c` is the derivative of `c` in the variable `y`, an endomorphism of `V`, the bounds for the derivative of `f` say

(1) `D_y c(x,y) = e^(u(x,y)N) B(x,y) e^(-xN)` with `|B| <= C`; `|e^(-uN) d/dx c| <= C`; `|d/dx u| <= C`.

**Bending of a sheet.** For `T >= 1` let `E(T)` be the supremum of `|U(f(z exp(y))) - U(f(z))|` over `z` in `G` and `y` in `V` with `|y| <= T`. It is finite, `E(T) <= CT`, and it is the same for `f` seen from any point. The constants `C_gamma` in the next lemma, and so all constants `C` that come from it later, may depend on `f`, but not on the base point.

**Lemma 1.** For every `gamma > 0` there is a `C_gamma` with `E(T) <= C_gamma T^gamma` for all `T >= 1`.

*Proof.* First let `E_1(T)` be the supremum over `y = tY_1`, `|t| <= T`, only. We use the proof in `qi-two-speed-limit-via-pansu-and-point-picking` for `G = H = C`, with `psi = 0`; then all dilations `D_(S,T)`, which multiply `a` by `S` and `V_i` by `T S^(i-1)`, are automorphisms of `G`, and no relation between `S` and `T` is needed for the convergence of the groups. We replace `M(T)` there by `E_1(T)`. Let `k(tau) = log E_1(e^tau)`. By Lemma 3 there, `k(tau) - tau -> -infinity`. Suppose that `k(tau) - gamma tau` is not bounded from above for some `gamma` in `(0,1)`. The proof of Lemma 4 there uses only these two facts: choose `tau_0` in `[0,A]` such that `k - gamma tau` is there within 1 of its supremum on `[0,A]`, then `tau_1 >= tau_0` such that `k - tau` is there within 1 of its supremum on `[tau_0,infinity)`, and put `T = e^(tau_1)`, `S = E_1(T)`. This gives the inequalities of Lemma 4 with `E_1` in place of `M`. Also `k(tau_1) - gamma tau_1 >= k(tau_0) - gamma tau_0 - 1`, which tends to infinity with `A`. So `S -> infinity`, and `S/T -> 0`. Now Section 4 there gives a continuous map `Phi : G -> G` with the properties 1, 2 and 4 of the theorem in `qi-two-speed-limits-give-conservation-laws`, and by the choice of base points `|u(b^x)| >= 1/2` for `b = Y_1` and some `|x| <= 1`. But Sections 1 to 4 of the route `abelian-by-line-cone-invariant-via-two-speed-limits` use only the properties 1, 2 and 4 (with `psi = 0`; the number `e` there may be any positive integer), and they give `u(p) = sigma t` for `p = exp(w) a^t`. So `u = 0` on `V`, a contradiction. So `E_1(T) <= C_gamma T^gamma`.
For general `y` choose distinct real numbers `r_1, ..., r_s`. The vectors `e^(-r_i N) Y_1` are a basis of `V` (Vandermonde), so `y = sum t_i e^(-r_i N) Y_1` with `|t_i| <= C|y|`, and `exp(y)` is the product of the `a^(-r_i) exp(t_i Y_1) a^(r_i)`. So `E(T) <= C(1 + E_1(CT))`. QED

Two more facts from Lemma 3 of the route `qi-two-speed-limit-via-pansu-and-point-picking`: there is an `r_0` such that for all maps `f` seen from any point

(2) `|u(x,0)| >= |x|/C` for `|x| >= r_0`; `r/C <= |c_1(0,rY_1)| <= Cr` for `r >= r_0`,

where `c_1` is the coordinate of `c` for `Y_1`.

## 2. An algebraic lemma

**Lemma 2.** For every `C_0` there are `alpha > 0` and `A`, `K_0` such that the following holds. Let `K >= K_0`, `1 <= Lambda <= K^(1/A)`, let `D` be an endomorphism of `V`, and `u` a function on `[-K,K]` with `|x|/C_0 <= |u(x)| <= C_0|x|` for `|x| >= C_0` and `|u(x)| <= C_0^2` for `|x| <= C_0`. If `|e^(-u(x)N) D e^(xN)| <= Lambda` for all `|x| <= K`, and `|D| <= Lambda`, then there is a `sigma` with `1/C_0 <= |sigma| <= C_0` and `|DN - sigma ND| <= K^(-alpha)`.

*Proof.* Let `R` and `J` be the operators `R(D) = DN`, `J(D) = ND` on endomorphisms. They commute, and a monomial in them of degree at least `2s-1` is 0. Let `P(x) = e^(xR - u(x)J) D = e^(-u(x)N) D e^(xN)`. Choose positive numbers `alpha_1 < beta_1 < alpha_2 < beta_2 < ... < beta_(2s-2) = 1 < alpha_(2s-1)` with `beta_d = 4s alpha_d` and `alpha_(d+1) = 4s beta_d`. Let `d` be the largest number in `1, ..., 2s-2` such that `|Q(D)| > K^(-alpha_d)` for some monomial `Q` of degree `d`. If there is none, then `|DN|` and `|ND|` are at most `K^(-alpha_1)`, and any `sigma` will do. Otherwise `|Q(D)| <= K^(-alpha_(d+1))` for all monomials of degree greater than `d`. Let `K' = K^(beta_d)`, and let `Q` be a monomial of degree `d-1`. For `|x| <= K'`,

`Q(P(x)) = Q(D) + x QR(D) - u(x) QJ(D) + r`, `|r| <= C K'^(2s) K^(-alpha_(d+1)) <= C`.

As `Q(P(x))` and `Q(D)` are at most `C Lambda`,

(3) `|x QR(D) - u(x) QJ(D)| <= C Lambda` for `|x| <= K'`.

Put `sigma = u(K')/K'`. By (3) for `x = K'`, `|QR(D) - sigma QJ(D)| <= C Lambda/K'`. For a suitable `Q` one of `QR(D)`, `QJ(D)` is larger than `K^(-alpha_d)`. If `A` and `K_0` are large, `Lambda/K'` is much smaller than `K^(-alpha_d)`. So for this `Q`, `|QJ(D)| >= K^(-alpha_d)/C`. Insert `QR(D)` into (3): `|sigma x - u(x)| |QJ(D)| <= C Lambda`. So `|u(x) - sigma x| <= C Lambda K^(alpha_d)` for `|x| <= K'`. Now

`e^(x(R - sigma J)) D = e^((u(x) - sigma x) J) P(x)`

has norm at most `C (Lambda K^(alpha_d))^s` for `|x| <= K'`. The left side is a polynomial in `x` of bounded degree. So its linear coefficient satisfies `|(R - sigma J) D| <= C Lambda^s K^(s alpha_d - beta_d) = C Lambda^s K^(-3s alpha_d)`. Take `alpha < alpha_1`, and `A` large. QED

(If the hypothesis holds for all real `x` with one `Lambda`, then `DN = sigma ND` with a suitable `sigma`: apply the lemma for `K -> infinity`.)

## 3. The averaged derivative

Let `f(1) = 1`. Fix a smooth function `chi >= 0` on `V` with integral 1 and support in the unit ball, and put `chi_L(y) = L^(-s) chi(y/L)`. Let

`c^L(y) = integral of c(0,y+w) chi_L(w) dw`, `D_L(y) = D c^L(y)`, the average of `D_y c(0,.)` near `y`.

Now `L` is large, and `|y| <= L^2`. Let `K = L^(1/(3s))`. We write `Lambda` for quantities that are at most `C_gamma L^(C gamma)` for every `gamma > 0`; we may choose `gamma` as small as we like, in the end depending only on `s` and the constants of `f`. So `|u(0,y)| <= E(L^2) <= Lambda`, and by (1)

(4) `|D^i c^L(y)| <= Lambda L^(1-i)` for `i = 1, 2, 3` and `|y| <= L^2`.

**Lemma 3.** There is a `theta > 0`, depending only on `s` and the constants of `f`, such that for `L` large and `|y| <= L^2` there is a `sigma` with `1/C <= |sigma| <= C` and `|D_L(y) N - sigma N D_L(y)| <= L^(-theta)`.

*Proof.* Let `D_L(y,x)` be the same average of `D_y c(x,.)`. For `|x| <= K`, by (1), `|u(x,y)| <= Lambda + CK <= CK`, so `|c(x,y) - c(0,y)| <= C K^s`. Move the derivative to `chi_L`: `|D_L(y,x) - D_L(y,0)| <= C K^s/L`. Next, `exp(y+w) a^x = exp(y) a^x exp(e^(-xN) w)`, so for `|w| <= 2L^2` the numbers `u(x,y+w)` and `u(x,y)` differ by at most `E(C K^(s-1) L^2) <= Lambda`. By (1), `e^(-u(x,0)N) D_L(y,x) e^(xN)` is an average of `e^((u(x,y+w) - u(x,0))N) B(x,y+w)`, so it is at most `Lambda`. Finally `e^(-u(x,0)N) (D_L(y,x) - D_L(y,0)) e^(xN)` is at most `C K^(s-1) K^s K^(s-1)/L <= C`. So `D = D_L(y,0)` and `u(x) = u(x,0)` satisfy the hypothesis of Lemma 2, by (2). QED

**The three layers.** Let `mu, p, q` be the coordinates of `D_L(y) Y_1` for `Y_1, Y_2, Y_3`, and `k` the coordinate of `D_L(y)Y_2` for `Y_2`. These are functions of `y`. We write `eta = L^(-theta)`, `c^L_i` for the coordinates of `c^L`, and `d_j` for the derivative in the direction `Y_j`. So `d_1 c^L_1 = mu`, `d_1 c^L_2 = p`, `d_1 c^L_3 = q`, `d_2 c^L_2 = k`. Apply Lemma 3 to `Y_1`, `Y_2`, and so on, with `N Y_i = Y_(i+1)`:

(5) `d_j c^L_1 = O(eta)` for `j >= 2`; `d_j c^L_2 = O(eta)` for `j >= 3`; `k = sigma mu + O(eta)`; `d_2 c^L_3 = sigma p + O(eta)`; `d_3 c^L_3 = sigma k + O(eta)`.

By (2) and continuity `c_1(0,y + rY_1) - c_1(0,y)` has one sign for all `y` and all `r >= r_0`, and absolute value between `r/C` and `Cr`. (Seen from another point `exp(y)` of the sheet, `c` changes by a translation and by `e^(-uN)`, and the first coordinate only by a translation.) So the integral of `d_1 c_1(0,.)` over each segment of length `r_0` in the direction `Y_1` has this sign and absolute value at least `r_0/C`, while `d_1 c_1(0,.)` is bounded and `chi_L` changes on such a segment only by `C/L` times its maximal size `C L^(-s)`. So for `L` large

(6) `1/C <= |mu| <= C`, and so `1/C <= |k| <= C`, `sigma = k/mu + O(eta)`, `1/C <= |d_3 c^L_3| <= C`.

Put `g = d_3 c^L_3`. Then

(7) `g = k^2/mu + O(eta)`, `d_2 c^L_3 = k p/mu + O(eta Lambda)`, and `|p|, |q| <= Lambda`.

## 4. The coefficients are almost constant

**Lemma 4.** There is a `delta > 0`, depending only on `s` and the constants of `f`, such that for `L` large the functions `mu`, `k`, `p` vary by at most `L^(-delta/2)` on the ball `|y| <= 8L`.

*Proof.* Put `delta = min(theta, 1)/100`. All factors `Lambda` below are at most `L^(delta/100)`. We use an elementary inequality: if a function on an interval of length `rho` satisfies `|h| <= H` and `|h''| <= Z`, then `|h'| <= 2H/rho + rho Z` there.

*Step 1. For `|t| <= L^(1+20 delta)`, `mu` changes by at most `L^(-20 delta)` along `tY_j`, `j >= 2`, and `p`, `k` along `tY_j`, `j >= 3`.* Let `h(y) = c^L_1(y + tY_j) - c^L_1(y)`. By (5), `|h| <= C L^(1 + 20 delta) eta <= C L^(1 - 80 delta)`, and `|D^2 h| <= Lambda/L`. With `rho = L^(1 - 40 delta)` we get `|Dh| <= C L^(-40 delta) + Lambda L^(-40 delta)`. The same for `c^L_2`.

Let `H_1 = L^(1+delta)`, `H_2 = L^(1+2 delta)`, `H_3 = L^(1+20 delta)`. Until Step 5 let `y_j = 0` for `j >= 4`.

*Step 2. `g = g_0 + O(L^(-17 delta))` with a constant `g_0`, for `|y_1|, |y_2| <= 4H_2`, `0 <= y_3 <= H_3`.* By (7) and Step 1, `g` changes by `O(L^(-20 delta) + eta)` along `Y_3` in this range. Let `i` be 1 or 2, `|r| <= 8H_2`. The integral of `g(y + rY_i + tY_3) - g(y + tY_3)` over `0 <= t <= H_3` is the second difference of `c^L_3` over a rectangle, so it is also the integral of `d_i c^L_3 (y + tY_i + H_3 Y_3) - d_i c^L_3 (y + tY_i)` over `t` from 0 to `r`, which is at most `Lambda |r|`. So `|g(y + rY_i) - g(y)| <= Lambda H_2/H_3 + C L^(-20 delta) <= C L^(-17 delta)`.

*Step 3. For `y_3 = 0`: `k = k_0(y_1) + O(L^(-17 delta))` and `p = l'(y_1) + y_2 k_0'(y_1) + O(L^(-6 delta))` for `|y_1|, |y_2| <= 2H_2`, where `k_0(y_1) = k(y_1,0)`, `l(y_1) = c^L_2(y_1,0)`.* By (7), `k^2 = g mu + O(eta) = g_0 mu(y_1,0) + O(L^(-17 delta))`. As `k` is continuous and `|k| >= 1/C`, the first statement follows. So `c^L_2 = l + y_2 k_0 + h` with `|h| <= C H_2 L^(-17 delta) = C L^(1 - 15 delta)`. By (4) the second derivative of `h` in `y_1` is at most `Lambda (1/L + H_2/L^2) <= L^(-1 + 3 delta)`. With `rho = L^(1 - 9 delta)`: `|d_1 h| <= C L^(-6 delta)`. And `p = d_1 c^L_2`.

*Step 4. `|k_0'| <= C L^(-1 - delta)` for `|y_1| <= H_1`, and `l'` varies by at most `L^(-delta/2)/4` for `|y_1| <= 8L`.* By (6), (7) and Steps 2, 3, `k/mu = g/k + O(eta) = g_0/k_0 + O(L^(-17 delta))`. So by (7) and Step 3

`d_2 c^L_3 = A(y_1) + y_2 B(y_1) + O(L^(-5 delta))`, `A = g_0 l'/k_0`, `B = g_0 k_0'/k_0`.

Let `y_1`, `y'_1` be in `[-H_1,H_1]` and `t = H_2` or `t = -H_2`. The second difference of `c^L_3` over the rectangle with these sides is the integral over `y_1` of a difference of values of `q`, at most `4 Lambda H_1`. It is also the integral over `y_2`. So

`|t (A(y'_1) - A(y_1)) + (t^2/2)(B(y'_1) - B(y_1))| <= 4 Lambda H_1 + C H_2 L^(-5 delta)`.

Take the difference and the sum for `t = H_2` and `t = -H_2`:

`|A(y'_1) - A(y_1)| <= 4 Lambda H_1/H_2 + C L^(-5 delta) <= L^(-0.9 delta)`,
`|B(y'_1) - B(y_1)| <= 8 Lambda H_1/H_2^2 + C L^(-5 delta)/H_2 <= L^(-1 - 2 delta)`.

`B` is the derivative of `g_0 log|k_0|`, which is bounded by `C`. So its integral over `[-H_1,H_1]` is at most `C`, and `|B| <= C/H_1 + L^(-1 - 2 delta) <= C L^(-1 - delta)` on this interval. This is the first statement. On `|y_1| <= 8L` it follows that `k_0` varies by at most `C L^(-delta)`, and `l' = A k_0/g_0` with `|A| <= Lambda` varies by at most `C L^(-0.9 delta) + Lambda C L^(-delta)`.

*Step 5. End.* On `|y| <= 8L` with `y_j = 0` for `j >= 3`: `k` varies by at most `C L^(-delta)`, by Step 3 and Step 4; so does `mu = k^2/g + O(eta)`; and `p = l' + y_2 k_0' + O(L^(-6 delta))` by at most `L^(-delta/2)/2`. Changes of `y_j`, `j >= 3`, are covered by Step 1. QED

*Remark.* This is where `s >= 3` is used. For `s = 2` there is no `c_3`, and `l'` may grow like a logarithm: `c_2 = y_1 log(1 + y_1^2)`.

## 5. Summation over the scales

**Lemma 5.** `|U(f(z exp(y))) - U(f(z))| <= C` for all `z` in `G` and `y` in `V`.

*Proof.* We may assume that `z = 1`, `f(1) = 1`. Write `mu_L, p_L` for the functions of Section 3 at the scale `L`, and `omega_L = p_L/mu_L`. Seen from the point `exp(y_0)` the function `c(0,.)` becomes `e^(-u_0 N)(c(0,y_0 + .) - c(0,y_0))` with `u_0 = u(0,y_0)`, so `D_L(y)` becomes `e^(-u_0 N) D_L(y_0 + y)`. The new functions at `y` are

(8) `mu_L(y_0+y)`, `p_L(y_0+y) - u_0 mu_L(y_0+y)`, `omega_L(y_0+y) - u_0`, in place of `mu_L`, `p_L`, `omega_L`.

*One scale.* `D_L * chi_(2L) = D_(2L) * chi_L`, since both are `D_y c(0,.) * chi_L * chi_(2L)` (we may take `chi` even). At 0 both sides involve only points with `|y| <= 2L`. By Lemma 4 for `L` and for `2L`, `mu_L(0)` and `mu_(2L)(0)` differ by at most `2L^(-delta/2)`, and the same holds for `p`. As `|p| <= Lambda` and `|mu| >= 1/C`, `omega_L(0)` and `omega_(2L)(0)` differ by at most `L^(-delta/3)`. By (8) this holds at every point `y_0` instead of 0. In the same way, by Lemma 4, `|omega_L(y) - omega_L(0)| <= L^(-delta/3)` for `|y| <= 8L`.

*All scales.* Let `|y| >= L_0`, and let `L = 2^n L_0` with `L <= |y| < 2L`. Then `omega_(L_0)(y) - omega_(L_0)(0)` is the sum of `omega_(L_0)(y) - omega_L(y)`, `omega_L(y) - omega_L(0)` and `omega_L(0) - omega_(L_0)(0)`, and so it is at most `C`, a geometric series. By (4) at the fixed scale `L_0`, for `f` seen from `exp(y)`, and (8), `|omega_(L_0)(y) - u(0,y)| <= C`; and `|omega_(L_0)(0)| <= C`. So `|u(0,y)| <= C`. For `|y| < L_0` this is clear. QED

## 6. The order of the sheets

By Lemma 5, `E` is bounded. So all quantities `Lambda` in Section 3 that come from `E` are now constants `C`. In particular `|D_L(0)| <= C` for all large `L`. Choose a sequence `L_i -> infinity` such that `D_(L_i)(0)` converges to an endomorphism `D`. Fix a real `x`. In the proof of Lemma 3, `D_L(0,x) - D_L(0,0) = O(1/L)` for fixed `x`, and `|e^(-u(x,0)N) D_L(0,x) e^(xN)| <= C`. So `|e^(-u(x,0)N) D e^(xN)| <= C` for all real `x`. By the remark after Lemma 2, `DN = sigma ND` with some `sigma`, `1/C <= |sigma| <= C`. So `e^(-u(x,0)N) D e^(xN) = e^((sigma x - u(x,0))N) D`. Apply this to `Y_1`. The coordinate for `Y_2` is `(sigma x - u(x,0)) mu + p`, with the coordinates `mu, p` of `D Y_1`, and `|mu| >= 1/C`. So `|u(x,0) - sigma x| <= C`. By Lemma 5, `|u(x,y) - u(x,0)| <= C`. This is statement 1 for `f(1) = 1`, and the general case follows by a translation.

*Cosets are kept.* `f(z exp V)` lies in a bounded neighbourhood of a coset, because the distance of `exp(c)a^u` from `exp(V) a^(u')` is at most `C|u - u'|`. Let `f*` be a quasi-inverse of `f`, and `w` in this coset. By statement 1 for `f`, `U(f*(w))` is within `C` of `U(z)`. So `f*(w)` is within `C` of a point of `z exp V`, and `w` is within `C` of its image. So the Hausdorff distance is bounded, with one bound for all cosets.

## 7. The normal form

Let `f(1) = 1`, smooth as in Section 1, and let `sigma` be as above. Let `phi` be the graded automorphism `X -> sigma X`, `Y_i -> sigma^(i-1) Y_i`. The map `f' = f o phi^-1` satisfies `|U(f'(z)) - U(z)| <= C`. So `f'` is at bounded distance from `f'' : exp(y) a^x -> exp(c'(x,y)) a^x`, where `c'` belongs to `f'`; and by (1) for `f'` and `|u' - x| <= C`, the endomorphism `e^(-xN) D_y c' e^(xN)` and the vector `e^(-xN) d/dx c'` are bounded. Put `b(exp(y)a^x) = e^(-xN)(c'(x,y) - y)`. Then `f''(z) = z exp(b(z))`. The derivative `Y_i b` is `e^(-xN)(D_y c' - 1)e^(xN) Y_i`, which is bounded, and `X b = -N b + e^(-xN) d/dx c'`. This is the first half of statement 2.

Conversely, let `b` be as in statement 2 and `F(z) = z exp(b(z))`. In the left invariant frame the derivative of `F` maps `Y_i` to `Y_i + Y_i b` and `X` to `X + [X,b] + X b = X + N b + X b`. So it is bounded, and `F` is Lipschitz. `F` maps each coset `U = x` to itself. If these restrictions are bijective with Lipschitz inverses, with one constant for the metrics of `exp V` (the coordinate `e^(-xN) y` on the coset), then `F` is bijective. The inverse has the form `F^-1(z) = z exp(b*(z))` with `b*(F(z)) = -b(z)`. So `Y_i b*` is bounded (almost everywhere), and since the derivative of `F` at `z` maps `X` to `X + v`, with a bounded `v` in `V`, `(X b* + N b*)(F(z)) = -(X b + N b)(z) - (v b*)(F(z))` is bounded. So `F^-1` is Lipschitz too, and `F` is a quasi-isometry.

## 8. Nothing else is kept

Let `S` be a closed connected subgroup, not 1, whose cosets are kept by all quasi-isometries. For `v` in `V`, `[g,v]` is spanned by `Nv`. So by the corollary in `qi-kept-subgroups-contain-rank-one-directions` the Lie algebra of `S` contains `V`. As `V` has codimension 1, `S = exp V` or `S = G`.

*The discrete groups.* Let `D` be a lattice in `G`. `D ∩ exp V` is a lattice in `exp V`, because `exp V` is rational: it is the centralizer of the commutator subgroup, which is rational (here `s >= 3` is used). So for `d` in `D` the cosets of `D ∩ exp V` and of `exp V` that contain `d` have the same finite Hausdorff distance, and quasi-isometries of `D` extend to `G`. Every coset of `exp V` is at bounded distance from one of the form `d exp V`: write `g = dk` with `k` in a fixed compact set, then `g exp V = d exp(V) k`. In the same way for `[D,D]` and `[G,G]`. QED

**Attempts.** (1) We first tried to find a quasi-isometry that bends the sheets by a logarithm. On a single plane `<Y_1,Y_2>` there is no obstruction: `Phi = y_1 y_2 log(y_1^2 + y_2^2)` has bounded `d_1^2 Phi` and `d_2^2 Phi`, while `d_1 d_2 Phi` grows like a logarithm, and `c_3 = d_1 Phi`, `c_2 = d_2 Phi` satisfy the linearised conditions that involve only this plane (`d_1 c_2 = u + O(1)`, `d_2 c_3 = u + O(1)`, and `d_1 c_3`, `d_2 c_2` bounded). The obstruction comes from the third direction `Y_3` and from the transport along `X`, which gives `d_3 c_2 = 0` and `d_3 c_3 = (d_2 c_2)^2/d_1 c_1` in the mean. (2) An average over boxes of one fixed shape is not enough, because then each scale may contribute a bounded amount. In Steps 2 to 4 the lengths `H_1 < H_2 < H_3` are therefore different powers of `L`.
