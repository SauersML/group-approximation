---
rg: 2
id: fixed-quality-suffices-for-lamplighter-groups-proof
kind: route
title: Pass to random points at infinity, where the relations become exact, take centres of bounded sets, and let the mixing shift remove the dependence on the point
target: fixed-quality-suffices-for-lamplighter-groups
requires:
  - matrix-scores-fit-a-group-iff-hyperlinear
---
We prove part 3 first. Let `M, tau, u, D` be as there.

## 0. Conventions

**Modules.** A *module* is a separable Hilbert space `H` with a normal right action of `M`. For modules `H', H` let `Hom(H', H)` be the space of bounded right `M`-linear maps, and `N(H) = Hom(H, H)`. So `Hom(L^2(M), L^2(M)) = M`, acting from the left. Every module is isomorphic to `p(L^2(M) (x) l^2)` for a projection `p` in `M (x) B(l^2)`, and `N(H) = p(M (x) B(l^2))p` has the faithful normal semifinite trace `Tr = tau (x) Tr`. It does not depend on the isomorphism, it is `tau` for `H = L^2(M)`, and `Tr(XX*) = Tr(X*X)` for `X` in `Hom(H', H)`. For such `X, Y` put `<X, Y> = Tr(X*Y)` and `||X||_2^2 = <X, X>`. Let `L^2(H', H)` be the Hilbert space completion of the `X` with `||X||_2 < infinity`; it is separable, and the contractions with finite 2-norm are closed in it. Isomorphisms of modules preserve all this.

**Centres.** A non-empty set `O` of diameter `R` in a Hilbert space has a unique centre: the point `F` for which `sup{||F - W||: W in O}` is smallest. It lies in the closed convex hull of `O`, and this supremum is at most `R/2^(1/2)` (Jung). Unitary and antiunitary maps, such as `X -> X*`, carry centres to centres.

**Rounding.** For a contraction `X = v|X|` (polar decomposition) in `Hom(H', H)` let `X' = v 1(|X| > 1/2)`, a partial isometry. *If `W` is a partial isometry and `||X - W||_2 < infinity`, then `||X' - X||_2 <= ||X - W||_2`.* For self-adjoint `X` and `W` with spectral projections `E` and `Q_(-1), Q_0, Q_1`, `||X - W||_2^2 = sum_j int |t - j|^2 dTr(E(t) Q_j)`, and `X' = f(X)` where `f(t)` is the sign of `t` if `|t| > 1/2` and 0 otherwise. As `|f(t) - t| <= |t - j|` for `t` in `[-1,1]` and `j = -1, 0, 1`, the claim follows. In general apply this to the self-adjoint maps of `H + H'` with the off-diagonal parts `X, X*` and `W, W*`.

**Points at infinity.** Let `nu` be a probability measure on the set `G` that gives positive weight to every element, `X` the product of copies of `G` over all `k` in `Z`, and `mu` the product measure. `Gamma` acts on `X`: `(gx)_k = g_k x_k` for `g` in `K`, and `(sx)_k = x_(k-1)`. The action preserves the null sets of `mu`, and `s` preserves `mu`. The same holds for the diagonal action on `(X^2, mu^2)` and `(X^3, mu^3)`. "Almost all" refers to these measures. As `Gamma` is countable, we may leave out a null set that is invariant under `Gamma`.

**Mixing.** Let `W = X` or `X^2`, with the shift `s`. The space `L^2_0(W)` of functions with integral 0 is, as a representation of `Z = <s>`, a multiple of the regular representation (products of basis functions of the coordinates are permuted freely). So `L^2_0(W) (x) E` has no nonzero invariant vector for any unitary representation of `Z` on a separable Hilbert space `E`, because the tensor product of the regular representation with any representation is a multiple of the regular one.

## 1. An exact kernel

For `x` in `X` and a finite interval `I` of integers let `x_I` in `K` be the element with coordinates `x_k` for `k` in `I` and 1 elsewhere. For `n >= 1` and `1 <= i <= n` let `I(n,i) = [-2n-i, 2n-i]` and `g(n,i,x) = s^i (x_(I(n,i)))^(-1)`. For `a, b` in `Gamma` let

`K^n_x(a,b) = (1/n) sum_(i=1..n) u(g(n,i,x) a)* u(g(n,i,x) b)`, an element of `M` with norm at most 1.

- If `c` is in `K` and `n` is large, then `(cx)_I = c x_I` for all `I = I(n,i)`, so `g(n,i,cx) c = g(n,i,x)` and `K^n_(cx)(ca, cb) = K^n_x(a,b)`.
- `(sx)_I = s x_(I-1) s^(-1)`, and `I(n,i) - 1 = I(n,i+1)`. So `g(n,i,sx) s = s^(i+1) (x_(I(n,i+1)))^(-1)`: this is `g(n,i+1,x)` for `i < n`. So `||K^n_(sx)(sa, sb) - K^n_x(a,b)|| <= 2/n`.

The functions `x -> K^n_x(a,b)` lie in the unit ball of the von Neumann algebra `L^infinity(X) (x) M`, which is compact and metrizable in the weak-* topology. So for a subsequence of `n` they converge for all `a, b`, to functions `x -> K_x(a,b)`. The maps `f -> f(c .)`, `c` in `Gamma`, are weak-* continuous. So, for almost all `x`, for all `a, b, c` in `Gamma`:

(1) `K_(cx)(ca, cb) = K_x(a,b)`; `K_x(a,a) = 1`; and the matrices `(K_x(a_i, a_j))` are positive for all finite lists of `a_i`.

(It is enough to have the first equation for the generators `c` in `K` and `c = s`.) Further:

(2) `K_x(a,b) = w + E_x` with `w = u(a^(-1)b)`, `||E_x||_2 <= D` and `Re tau(w* E_x) >= - D^2/2`.

Indeed let `v = u(ga)* u(gb)`. As `u(ga) u(a^(-1)b)` is within `D` of `u(gb)`, `||v - w||_2 <= D`. As `v` and `w` are unitary, `Re tau(w* v) >= 1 - D^2/2`. This passes to averages and weak-* limits: `Re tau(w* K_x) >= 1 - D^2/2`. As `||K_x|| <= 1`, `||E_x||_2^2 <= 1 + 1 - 2 Re tau(w* K_x) <= D^2`.

## 2. The modules `H_x`

Let `H_x` be the Hilbert space spanned by symbols `V_a zeta`, `a` in `Gamma`, `zeta` in `L^2(M)`, with `<V_a zeta, V_b eta> = <zeta, K_x(a,b) eta>`; this is positive by (1). With `(V_a zeta)m = V_a(zeta m)` it is a module. We write `V_a^x` for the map `zeta -> V_a zeta` from `L^2(M)` to `H_x`. It is an isometry, right `M`-linear, and

(3) `V_a^x* V_b^x = K_x(a,b)`.

By (1) there are isomorphisms of modules `theta_c: H_x -> H_(cx)` with `theta_c V_a^x = V_(ca)^(cx)`, and `theta_c theta_d = theta_(cd)`. *Measurability.* Choose `l_a > 0` with `sum l_a^2 = 1`, and let `T_x` be the contraction from `L^2(M) (x) l^2(Gamma)` to `H_x` that is `l_a V_a^x` on the copy of `L^2(M)` with number `a`. `T_x* T_x` has the entries `l_a l_b K_x(a,b)`, so it is a measurable function of `x`. Let `q_x` in `M (x) B(l^2(Gamma))` be its support projection. The polar decomposition of `T_x` identifies `H_x` with `q_x(L^2(M) (x) l^2(Gamma))`. So all `L^2(H_y, H_x)` lie in one separable Hilbert space, and the constructions below, which start from the countably many `V_a^x`, are measurable.

For `x, y` in `X` and `a` in `Gamma` let `W_a^(xy) = V_a^x V_a^y*` in `Hom(H_y, H_x)`, a partial isometry with `||W_a^(xy)||_2 = 1`. So `theta_c W_a^(xy) theta_c* = W_(ca)^(cx,cy)`. By (3) and (2), with `w = u(a^(-1)b)`,

`Re <W_a^(xy), W_b^(xy)> = Re tau(K_y(a,b)* K_x(a,b)) = 1 + Re tau(w* E_x) + Re tau(E_y* w) + Re tau(E_y* E_x) >= 1 - 2D^2`.

So the set `O_(xy) = {W_a^(xy): a in Gamma}` has diameter at most `2D`. Let `F_(xy)` be its centre, a contraction within `2^(1/2) D` of all `W_a^(xy)`, and let `J_(xy) = (F_(xy))'` be its rounding. So with `g = 2 * 2^(1/2) D`, `g^2 = 8 D^2`:

(4) `||J_(xy) - W_a^(xy)||_2 <= g` for all `a`; `J_(yx) = J_(xy)*`; `theta_c J_(xy) theta_c* = J_(cx,cy)` for all `c` in `Gamma`.

## 3. The point at infinity disappears

**Lemma.** Let `W = X` or `X^2`, and let `Phi(x;w)` in `L^2(H_x, H_x)` have bounded 2-norm and be measurable in `x` in `X`, `w` in `W`, with `Phi(sx; sw) = theta_s Phi(x;w) theta_s*` almost everywhere. Then `Phi(x;w)` does not depend on `w`, almost everywhere.

It will be applied to products of the `J_(xy)`, whose 2-norms are at most `1 + g`.

*Proof.* Let `E` be the Hilbert space of square integrable sections `x -> phi(x)` in `L^2(H_x, H_x)`, with the unitary map `(T phi)(sx) = theta_s phi(x) theta_s*` (`s` preserves `mu`). Then `Phi` is a vector in `L^2(W) (x) E`, and it is invariant under the tensor product of the shift and `T`. By *Mixing* its component in `L^2_0(W) (x) E` is 0. QED

Apply this to `J_(xy) J_(xy)*` with `w = y`. So `J_(xy) J_(xy)* = P_x` for a projection `P_x` in `N(H_x)`, for almost all `x, y`. As `J_(yx) = J_(xy)*`, also `J_(xy)* J_(xy) = P_y`. So `J_(xy)` is a unitary map from `P_y H_y` to `P_x H_x`. Apply the lemma to `J_(xy) J_(yz) J_(zx)` with `w = (y,z)`. So for almost all `x, y, z`

(5) `J_(xy) J_(yz) = psi_x J_(xz)`, where `psi_x` is a unitary map of `P_x H_x`, and `theta_c psi_x theta_c* = psi_(cx)`.

**The factor `psi`.** Taking adjoints in (5), `J_(zy) J_(yx) = J_(zx) psi_x*`; by (5) for `(z,y,x)` it is also `psi_z J_(zx)`. So, with other names, `psi_x J_(xz) = J_(xz) psi_z*` for almost all `x, z`; hence also `psi_x* J_(xz) = J_(xz) psi_z`. Use this twice: `psi_x J_(xy) J_(yz) = J_(xy) psi_y* J_(yz) = J_(xy) J_(yz) psi_z`. With (5) this is `psi_x psi_x J_(xz) = psi_x J_(xz) psi_z`, so `psi_x J_(xz) = J_(xz) psi_z`. Comparing, `psi_z = psi_z*`. So `psi_x` is self-adjoint and unitary on `P_x H_x`. Let `r_x = (P_x - psi_x)/2` and `P'_x = P_x - r_x`, projections in `N(H_x)`; on `P'_x H_x`, `psi_x` is 1. As `J_(xz)` intertwines `psi_z` and `psi_x`, it intertwines `P'_z` and `P'_x`. Put `J'_(xy) = J_(xy) P'_y = P'_x J_(xy)`. Then for almost all `x, y, z`

(6) `J'_(xy) J'_(yz) = J'_(xz)`, `J'_(yx) = J'_(xy)*`, `J'_(xy) J'_(yx) = P'_x`, `theta_c J'_(xy) theta_c* = J'_(cx,cy)`.

**Sizes.** Write `W_(xy) = W_1^(xy)`, `G_(xy) = J_(xy) - W_(xy)`, `||G_(xy)||_2 <= g`, and `t = Tr P_x = ||J_(xy)||_2^2 = Tr P_y`, a constant.

- `|t - 1| <= g^2`. For `W_(xy)* J_(xy)` is a contraction with left support under the projection `V_1^y V_1^y*` of trace 1 and right support under `P_y`, so `|Tr(W_(xy)* J_(xy))| <= min(1,t)`, and `g^2 >= ||G_(xy)||_2^2 >= t + 1 - 2 min(1,t) = |t - 1|`.
- `Tr r_x <= (5/2) g^2 = 20 D^2`. For `2 Tr r_x = t - Tr psi_x`, and `Tr psi_x = Tr(J_(xy) J_(yz) J_(zx))`. Insert `J = W + G`. The term without `G` is `Tr(V_1^x V_1^x*) = 1`. As `W_(yz) W_(zx) = W_(yx)`, the terms with one `G` are `<W_(xy), G_(xy)>` and the two others of this kind; their real parts are `(t - 1 - ||G||_2^2)/2 >= (t - 1 - g^2)/2`, since `t = ||W + G||_2^2`. The other terms are `Tr(G_(xy) G_(yz) J_(zx) + G_(xy) W_(yz) G_(zx) + W_(xy) G_(yz) G_(zx))`, at most `3 g^2` in absolute value. So `Tr psi_x >= 1 + (3/2)(t-1) - (9/2) g^2`, and `2 Tr r_x <= -(t-1)/2 + (9/2) g^2 <= 5 g^2`.
- So `t' = Tr P'_x` satisfies `1 - 28 D^2 <= t' <= 1 + 8 D^2`.

## 4. The representation

Let `L` be the space of measurable families `zeta = (zeta_x)`, `zeta_x` in `P'_x H_x`, with `zeta_x = J'_(xy) zeta_y` for almost all `x, y`. By (6) `||zeta_x||` is almost everywhere constant; let this be the norm of `zeta`. Fix `y_0` such that (6) with `y_0` in the place of one of the three points holds for almost all pairs of the two others. Then `eta -> (J'_(x y_0) eta)_x` is an isomorphism of `P'_(y_0) H_(y_0)` with `L`. (It maps into `L` by (6). If `zeta` is in `L`, then `J'_(y_0 x) zeta_x = J'_(y_0 x) J'_(xy) zeta_y = J'_(y_0 y) zeta_y` for almost all `x, y`, so this is a constant `eta`, and `zeta_x = J'_(x y_0) eta`.) So `L` is a module, `Tr 1 = t'` in `N(L)`, and for almost all `x` the evaluation `zeta -> zeta_x` is an isomorphism from `L` to `P'_x H_x`.

For `c` in `Gamma` let `(pi(c) zeta)_x = theta_c zeta_(c^(-1)x)`. By (6) this is in `L`, and `pi` is a homomorphism from `Gamma` to the unitary group of `N(L)`.

Look at `pi(c)` through the evaluation at `x`. As `zeta_(c^(-1)x) = J'_(c^(-1)x, y) J'_(yx) zeta_x` for almost all `y`, it is

`A' = theta_c J'_(c^(-1)x, y) J'_(yx) = A P'_x`, with `A = theta_c J_(c^(-1)x, y) J_(yx)`, a unitary map of `P_x H_x`.

Compare it with `Q = theta_c W_(c^(-1)x, y) W_(yx) = theta_c V_1^(c^(-1)x) V_1^x* = V_c^x V_1^x*`. By (4)

(7) `||A - Q||_2 <= 2g`, and `||A' - A||_2 = ||A r_x||_2 = (Tr r_x)^(1/2) <= (20)^(1/2) D`.

**Part 3.** Let `V = P'_x V_1^x`, a contraction from `L^2(M)` to `P'_x H_x`. Then `V* pi(c) V = V_1^x* A' V_1^x`, and `V_1^x* Q V_1^x = V_1^x* V_c^x = K_x(1,c)` is within `D` of `u(c)` by (2). As `||V_1^x* Y V_1^x||_2 <= ||Y||_2`, the distance of `V* pi(c) V` and `u(c)` is at most `(20)^(1/2) D + 4 * 2^(1/2) D + D <= 12 D`. (The unitary `u(1)` is within `D` of 1, so nothing changes if `u(1)` is not 1.) Identify `L` with `p(L^2(M) (x) l^2)`.

**Traces.** We show for `c` in `Gamma`

(8) `|Tr pi(c)| <= |tau(u(c))| + (1 + 4 * 2^(1/2)) D + 28 D^2`.

Let `e = V_1^x V_1^x*`, of trace 1. `Tr pi(c) = Tr A' = Tr A - Tr(A r_x)`, and `|Tr(A r_x)| <= Tr r_x <= 20 D^2`. Further `Tr A = Tr(Ae) + Tr((1-e) A (1-e))`. As `Q = Qe`, `|Tr(Ae) - Tr Q| <= ||A - Q||_2 ||e||_2 <= 2g`, and `Tr Q = tau(V_1^x* V_c^x) = tau(K_x(1,c))` is within `D` of `tau(u(c))`. Finally `A = P_x A P_x`, so the last term is at most `||P_x (1-e)||_2^2 = ||J_(yx)(1-e)||_2^2 = ||(J_(yx) - W_(yx))(1-e)||_2^2 <= g^2 = 8 D^2`.

## 5. Part 1

Let `S_1, S_2, ...` be finite sets that contain 1, with `S_n` in `S_(n+1)` and union `Gamma`, and let `u_x^(n)`, `x` in `S_n`, be unitary matrices of size `d_n` as in part 1. Let `R` be the tracial ultraproduct of the matrix algebras of size `d_n`, a finite factor, and `u(x)` in `U(R)` the class of `(u_x^(n))_n`. So `||u(a)u(b) - u(ab)||_2 <= D = 1/13` for all `a, b` in `Gamma`, and `|tau(u(c))| <= 1/13` for `c` not 1, as `u(1) = 1`. The von Neumann algebra `M` in `R` generated by all `u(a)` has a separable predual. So part 3 and (8) apply. For `c` not 1, `|Tr pi(c)| <= (2 + 4 * 2^(1/2))/13 + 28/169 < 0.76`, and `Tr pi(1) = t' >= 1 - 28/169 > 0.83`. So `pi` is injective. Its values are unitary elements of `p (M (x) B(l^2)) p`, which lies in `p (R (x) B(l^2)) p`. As `R` is a factor and `p` has trace at most `1 + 8/169 < 2`, `p` is equivalent in `R (x) B(l^2)` to a projection `p'` in the algebra of `2 x 2` matrices over `R`, which is the tracial ultraproduct of the matrix algebras of size `2 d_n`. `p'` is the class of a sequence of projections `p_n`. So `Gamma` embeds in the unitary group of the tracial ultraproduct of the matrix algebras `p_n M_(2 d_n) p_n`. So `Gamma` is hyperlinear (Pestov, [arXiv:0804.3968](https://arxiv.org/abs/0804.3968)), and so is its subgroup `G`.

## 6. Part 2

Suppose that every finite subset `S = S^(-1)` of `Gamma` that contains 1 has a fit of weight 1 with error at most `e = 10^(-9)`. This is below `14^(-4)`, so part 1 of `matrix-scores-fit-a-group-iff-hyperlinear`, with the constant 13.1 that holds in this range, gives unitary matrices with `u_1 = 1` and with both errors at most `13.1 e^(1/4) < 0.074 < 1/13`. For other finite sets that contain 1 restrict from the union of the set and its inverses. By part 1 `G` is hyperlinear. QED
