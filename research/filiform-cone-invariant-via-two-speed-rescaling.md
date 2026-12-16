---
rg: 2
id: filiform-cone-invariant-via-two-speed-rescaling
kind: route
title: Rescale a quasi-isometry with two different speeds in the directions a and y_1; the limit is a homomorphism between the rescaled groups
target: filiform-cone-first-deformation-is-qi-invariant
requires: []
---
Notation as in the target. `N_g` is the span of `y_1, ..., y_n`, an ideal of `g`; `N` is the linear map `ad(a)` on it, so `N y_i = y_(i+1)`, `N y_n = 0`. We write `y_i^x = exp(x y_i)` and `a^x = exp(xa)`.

## 0. Normal form and coordinates

Let `g` have the graded algebra of `L_n`, and let `g^i` be the lower central series, `g^1 = g`. The elements `x` with `[x,g^2]` in `g^4` form an ideal `B` of codimension 1 that contains `g^2`, because this is so in `L_n` (here `n >= 3` is used: `[a,y_2] = y_3` is not 0). Take `a` outside `B`, `y_1` in `B` outside `g^2`, and `y_(i+1) = [a,y_i]`. Then `y_i` is in `g^i`, and `a, y_1, ..., y_n` is a basis. The brackets `[y_i,y_j]` vanish in the graded algebra, so they lie in `g^(i+j+1)`. This is the normal form.

Every element of `G` is uniquely `exp(sum n_k y_k) a^U`; we use `(n_1, ..., n_n, U)` as coordinates, also for `H`. `U` is a homomorphism to `R`. For `r > 0` let `S_r` multiply `n_k` by `r^k` and `U` by `r`.

**Two-speed scaling.** For `S, T >= 1` let `D = D_(S,T)` be the linear map `a -> S a`, `y_i -> T S^(i-1) y_i`. Let `G_(S,T)` be the Lie group with the bracket on the space `g` for which `D` is an isomorphism onto `g`. This bracket is

(1) `[a,y_i] = y_(i+1)`, `[y_i,y_j] = sum over k > i+j of c_ij^k (T / S^(k-i-j+1)) y_k`.

In coordinates `D` multiplies `n_k` by `T S^(k-1)` and `U` by `S`. For `T = S = r` the map is `S_r`, and `G_(r,r)` converges to `L_n` as `r -> infinity`.

**Lemma 1 (short products).** Let Lie brackets on the space `g`, all nilpotent, converge to a bracket for which `a` and `y_1` generate `g`. There is a number `q`, and for every `rho > 0` a `delta > 0`, such that in all groups late in the sequence every element with coordinates of size at most `delta` is a product of at most `q` elements `a^x`, `y_1^x` with `|x| <= rho`.

*Proof.* In the limit group some product map `(x_1, ..., x_q') -> a^(x_1) y_1^(x_2) a^(x_3) ...`, restricted to `|x_i| < rho`, is a submersion at some point, because `a` and `y_1` generate; the length `q'` can be taken independent of `rho`, because the product maps are polynomial, so if the rank is full at one point, it is full at points arbitrarily close to 0. Multiply by the inverse of the product at that point. The result is a submersion at a point with value 1. The product maps of the groups in the sequence converge to it with their
derivatives, so their images contain a fixed neighbourhood of 1. QED

## 1. What Pansu and Xie give

Let `f : G -> H` be a quasi-isometry, and for `z` in `G` let `f_z(g) = f(z)^-1 f(zg)`. `C` stands for constants that depend only on `f` and `n`; it may grow from line to line.

**Lemma 2.** For every `eps > 0` there is an `r_0` such that for all `z` in `G` and `r >= r_0` there are real `lambda`, `mu` with absolute values in `[1/C, C]`, such that in the coordinates of `H`, for all `|x| <= 1`,

- `S_(1/r) f_z(y_i^(r^i x))` differs from `exp(lambda^(i-1) mu x y_i)` by at most `eps`, for `i = 1, ..., n`;
- `S_(1/r) f_z(a^(rx))` has `U`-coordinate within `eps` of `lambda x`, and its other coordinates are bounded by `C`.

*Proof.* If not, there are `z_k` and `r_k -> infinity` that violate this. By Pansu's theorem on asymptotic cones the maps `S_(1/r_k) f_(z_k) S_(r_k)` have a subsequence that converges, uniformly on compact sets, to a bilipschitz homeomorphism `F` of `L_n` with `F(1) = 1`. (The rescaled distances of `G`, in these coordinates, converge to a Carnot-Caratheodory distance of `L_n` uniformly on compact sets: compare a path with the horizontal path that has the same `a`- and
`y_1`-components; the end points differ by `O(1/r)` in coordinates, and by Lemma 1 by `o(1)` in distance.) By Xie's theorem (https://arxiv.org/abs/1308.3027, Theorem 1.1; here `n >= 3` is used) `F` is a composition of left translations, graded automorphisms, and maps that send every coset `a^x A`, `A = exp N_g`, to itself by a right multiplication with an element of `A` that depends only on `x`. Since `A` is abelian in `L_n` and
normal, induction over the composition gives `F(gy) = F(g) phi(y)` for `g` in `L_n`, `y` in `A`, where `phi` is the product of the graded automorphisms, and `U(F(g)) = lambda U(g)`. A graded automorphism has the form `a -> lambda a + tau y_1`, `y_i -> lambda^(i-1) mu y_i` (Xie, Lemma 3.3). The bounds hold since `F` is `C`-bilipschitz. This is a contradiction. QED

## 2. The choice of the two scales

Let `e = min(e(G), e(H))`. If `e` is infinite there is nothing to prove. Suppose `e` is finite. For `T >= 1` let

`E(T)` = supremum of `|U(f(z y_1^t)) - U(f(z))|` over `z` in `G` and `|t| <= T`, and `M(T) = max(E(T), T^(1/(e+1)))`.

`E` is nondecreasing, `E(T) <= C T`, and `E(T)/T -> 0` by Lemma 2 with `i = 1`. So with `beta = 1/(2e+2)` we have `M(T)/T^beta -> infinity` and `M(T)/T -> 0`.

**Lemma 3.** There are `T_m -> infinity` with `M(R T_m) <= e_0 R M(T_m)` for all `R >= 1` and `M(theta T_m) <= e_0^2 theta^beta M(T_m)` for `1/T_m <= theta <= 1`, where `e_0 = 2.718...`.

*Proof.* Let `h(tau) = log M(exp tau)`, `tau >= 0`. Then `h(tau) - beta tau -> infinity` and `h(tau) - tau -> -infinity`. For given `L` choose `tau_0` in `[0,L]` with `h(tau) - beta tau <= h(tau_0) - beta tau_0 + 1` on `[0,L]`; then `tau_0 -> infinity` with `L`. Choose `tau_1 >= tau_0` with `h(tau) - tau <= h(tau_1) - tau_1 + 1` for all `tau >= tau_0`. Put `T = exp(tau_1)`. For `tau >= tau_1` this is the first inequality. For
`tau_0 <= tau <= tau_1` it gives `h(tau) <= h(tau_1) - (tau_1 - tau) + 1`, and for `tau <= tau_0` we get `h(tau) <= h(tau_0) - beta(tau_0 - tau) + 1 <= h(tau_1) - beta(tau_1 - tau) + 2`. QED

Put `S_m = M(T_m)`. Then `S_m -> infinity`, `S_m/T_m -> 0`, and `kappa_m = T_m/S_m^(e+1)` is in `(0,1]`. Pass to a subsequence with `kappa_m -> kappa`. By (1) the groups `G_(S_m,T_m)` converge to a group `G'` with

(2) `[a,y_i] = y_(i+1)`, `[y_i,y_j] = kappa c_ij^(i+j+e) y_(i+j+e)`,

and `H_(S_m,T_m)` converges to a group `H'` of the same form with the constants of `H`. (If `e(G) > e` the constants in (2) are 0; the same for `H`.) In `G'` and `H'` the brackets `[y_i,y_j]` lie in the span of the `y_k` with `k >= i+j+1`, in particular `k >= 4`.

If `S_m = E(T_m)` for infinitely many `m`, keep only these `m` and choose `z_m` in `G` with

(3) `|U(f(z_m y_1^t)) - U(f(z_m))| >= S_m/2` for some `|t| <= T_m`.

Otherwise `kappa_m = 1` for all large `m`, so `kappa = 1`, and `z_m` is arbitrary.

## 3. The limit map

With `D_m = D_(S_m,T_m)` let `Phi_m = D_m^-1 f_(z_m) D_m`, a map from `G_(S_m,T_m)` to `H_(S_m,T_m)` with `Phi_m(1) = 1`.

**Lemma 4.** After passing to a subsequence, `Phi_m` converges uniformly on compact sets to a continuous map `Phi : G' -> H'`. Write `u = U o Phi`. For every `p` in `G'` there are nonzero real numbers `lambda(p)`, `Lambda_1(p), ..., Lambda_n(p)` with:

- (a) `Phi(p a^x) = Phi(p) a^(lambda(p) x)` for all real `x`;
- (b) `Phi(p y_i^x) = Phi(p) nu(x) a^(u(p y_i^x) - u(p))`, where `nu` is the curve in `exp N_h` with `nu(0) = 1` and `nu^-1 dnu/dx = Lambda_i(p) exp((u(p y_i^x) - u(p)) N) y_i`.

*Proof.* We look at increments `Phi_m(p)^-1 Phi_m(pg)`. They are again of the form `D_m^-1 f_z D_m (g)`, with `z = z_m D_m(p)`, and the estimates below are uniform in `z`.

*Direction a.* `D_m a^x = a^(S_m x)`. Let `|x| <= R`. By Lemma 2 with `r = R S_m` the increment has `U`-coordinate `lambda x + o(1)`, and its coordinate `n_k` is `O(S_m^k / (T_m S_m^(k-1))) = O(S_m/T_m)`, uniformly in `x`.

*Direction `y_i`.* `D_m y_i^x = y_i^(T_m S_m^(i-1) x)`. Let `|x| <= X`. Cut the segment from 0 to `x` into at most `X T_m/S_m + 1` pieces, so that each piece becomes a displacement by `y_i^(S_m^i xi)` with `|xi| <= 1`. By Lemma 2 with `r = S_m` the image of the `l`-th piece is a displacement in `H` whose coordinate `n_i` is `S_m^i (Lambda_l xi + o(1))`, whose other `n_k` are `o(S_m^k)`, and whose `U` is `o(S_m)`; here `Lambda_l` is a number with absolute value in
`[1/C, C]`. After `D_m^-1` the coordinate `n_i` is `(S_m/T_m)(Lambda_l xi + o(1))` and the other `n_k` are `(S_m/T_m) o(1)`. Let `u_l` be the `U`-coordinate, divided by `S_m`, of the increment up to the beginning of the `l`-th piece. The elements multiply by the rule `(nu a^u)(nu' a^(u')) = nu exp(exp(uN) log nu') a^(u+u')`. So the part of the increment in `exp N_h` is the product over `l`, in this order, of the elements

(4) `exp( (S_m/T_m) ( Lambda_l xi exp(u_l N) y_i + o(1) ) )`,

as long as the `u_l` stay bounded.

*Compactness.* For `i = 1` we have `|u_l| <= E(X T_m)/S_m`, at most `e_0 X` for `X >= 1` and at most `e_0^2 X^beta` for `1/T_m <= X <= 1`, by Lemma 3. So by (4) the increment along `y_1^x` is bounded for bounded `x`, and it is small if `x` is small and `m` is large. The same holds along `a^x`. By Lemma 1, applied to the groups `G_(S_m,T_m)`, increments along all `g` in a small neighbourhood of 1 are small for large `m`, uniformly in the base point, and those along `g` in a compact set are bounded. (An increment along a product of at most `q` factors is a product of `q` increments with other base points, and every compact set is contained in a fixed power of the small neighbourhood.) So the `Phi_m` are bounded and equicontinuous
up to errors that tend to 0, and a subsequence converges to a continuous map.

*Conclusion.* (a) follows from the direction `a`: for fixed `p` a subsequence of the numbers `lambda` converges, and the limit does not depend on it, because `Phi` is given; it does not depend on `x` either, since in Lemma 2 one `lambda` serves all `|x| <= 1` and hence, with `r = R S_m`, all `|x| <= R`. For (b), in the direction `y_i` the `u_l` now converge uniformly to `u(p y_i^x) - u(p)`. The step functions with the values `Lambda_l` have a subsequence that converges weakly-* to a bounded function `Lambda(x)`. The product
(4) is, up to `o(1)`, the solution at `x` of a linear differential equation on a nilpotent group whose coefficient is a step function, and such a solution is a polynomial in iterated integrals of the coefficient. These coefficients are products of a weakly-* convergent and a uniformly convergent sequence, so they converge weakly-*; their primitives converge uniformly, and so do the iterated integrals. The limit is the solution of `nu^-1 dnu/dx = Lambda(x) exp((u(p y_i^x) - u(p))N) y_i`. The coordinate `n_i` of `nu(x)` is the integral of `Lambda` from 0 to `x`. On the other hand apply Lemma 2 with `r = r_m = (R T_m S_m^(i-1))^(1/i)`: since `r_m^i = R T_m S_m^(i-1)`, the coordinate `n_i` of the increment along `y_i^x` is `Lambda x + o(1)` for all `|x| <= R` with one number `Lambda`, `1/C <= |Lambda| <= C`. So `Lambda(x)` is constant almost everywhere. QED

## 4. The limit map is a homomorphism

Fix `p`. Replacing `Phi` by `Phi(p)^-1 Phi(p .)`, which has the same properties, we may assume `p = 1` and `Phi(1) = 1`; so `u(1) = 0`. Let `n_1, n_2, n_3` be the first three coordinates of `Phi`. Since brackets in `N_h` start at `y_4`, these coordinates are additive in `exp N_h`. By (b) they change as follows along a line `x -> q y_i^x` that starts at `q`:

(5) `i = 1`: by `Lambda_1(q) x`, by `Lambda_1(q) int u`, by `Lambda_1(q) int u^2/2`; `i = 2`: by `0`, by `Lambda_2(q) x`, by `Lambda_2(q) int u`; `i = 3`: `n_1`, `n_2` do not change; `i >= 4`: none of the three changes.

Here `int` is the integral from 0 to `x` of the function along the line. We compare two ways to the same point. In `G'`, for `i >= 2`,

(6) `y_i^x y_1^t = y_1^t y_i^x r`, where `r` is a product of elements `y_j^(x_j)` with `j >= i+2`.

**Step 1: `Lambda_1(y_i^x) = Lambda_1(1)` for `i >= 2`.** Compare `n_1` in (6): `Lambda_1(y_i^x) t = Lambda_1(1) t`. Write `mu = Lambda_1(1)`.

**Step 2: `u(y_i^x) = 0` for `i >= 3`.** Compare `n_2` in (6): `mu int_0^t u(y_i^x y_1^s) ds = mu int_0^t u(y_1^s) ds` for all `t`. The derivative at `t = 0` is the statement.

**Step 3: `Lambda_2(y_1^t) = Lambda_2(1)` and `u(y_2^x y_1^t) = u(y_1^t)`, in particular `u(y_2^x) = 0`.** Compare `n_2` in (6) for `i = 2`:

`Lambda_2(1) x + mu int_0^t u(y_2^x y_1^s) ds = mu int_0^t u(y_1^s) ds + Lambda_2(y_1^t) x`.

Here `y_2^x y_1^s = y_1^s exp(x eta_s)` with `eta_s` in the commutator algebra of `G'`, continuous in `s`. So `exp(x eta_s)` is a product of at most `C_t (1 + |x|^(1/2))` elements `a^v`, `y_1^v` with `|v| <= 1`, for all `s` between 0 and `t`. On each of them `u` changes by a bounded amount, by (a) and because `|u(q y_1^v) - u(q)| <= e_0` for all `q` and `|v| <= 1`, by Lemma 3. So `u(y_2^x y_1^s) - u(y_1^s) = O(1 + |x|^(1/2))`. Divide by `x` and let `x -> infinity`. This gives `Lambda_2(y_1^t) = Lambda_2(1)`. Then the two integrals are equal for all `t`,
and so are the integrands.

Since `p` was arbitrary, `u(q y_i^x) = u(q)` for all `q` in `G'` and `i >= 2`.

**Step 4: `u(y_1^t) = 0`.** Compare `n_3` in (6) for `i = 2`. On the left, `n_3 = 0` at `y_2^x`, because `u = 0` on the way, and then it changes by `mu int_0^t u(y_2^x y_1^s)^2/2 ds = mu int_0^t u(y_1^s)^2/2 ds`. On the right it is `mu int_0^t u(y_1^s)^2/2 ds + Lambda_2(1) x u(y_1^t)`, because `u` is constant along `y_1^t y_2^x`. So `Lambda_2(1) x u(y_1^t) = 0`.

So `u(q y_i^x) = u(q)` for all `q` and all `i >= 1`, and (b) becomes `Phi(q y_i^x) = Phi(q) y_i^(Lambda_i(q) x)`.

**Step 5: `Lambda_1` and `lambda` are constant.** By (a) and (b), `lambda` is constant along lines in the direction `a`, and `Lambda_1` along lines in the direction `y_1`. In `G'` we have `a^s y_1^t a^-s = exp(t exp(sN) y_1) = y_1^t r'`, where `r'` is a product of elements `y_j^(x_j)`, `j >= 2`. The value of `Phi` on the left is

`a^(lambda(1)s) y_1^(Lambda_1(a^s) t) a^(-lambda(a^s y_1^t) s)`.

Its coordinate `n_1` is `Lambda_1(a^s) t`; at the right it is `Lambda_1(1) t`. So `Lambda_1(a^s) = Lambda_1(1)`. Its `U` is `(lambda(1) - lambda(a^s y_1^t)) s`; at the right it is 0. So `lambda(a^s y_1^t) = lambda(1) = lambda(a^s)` for `s` not 0; since the base point was arbitrary, `lambda` is constant along lines in the direction `y_1`. The elements `a^s` and `y_1^t` generate `G'`, so both functions are constant.

Hence `Phi(q a^x) = Phi(q) a^(lambda x)` and `Phi(q y_1^x) = Phi(q) y_1^(mu x)` for all `q`, with constants `lambda, mu` that are not 0. As `a^x` and `y_1^x` generate `G'`, `Phi` is a homomorphism `G' -> H'`.

## 5. Conclusion

By Step 4, `u` is constant along lines in the direction `y_1`. But (3) says `|u(y_1^t)| >= 1/2` for some `|t| <= 1`. So (3) is impossible, and we are in the case `kappa = 1`. The homomorphism `Phi` maps `a` to `lambda a` and `y_1` to `mu y_1`, so `y_i` to `lambda^(i-1) mu y_i`. Apply it to `[y_i,y_j]` in (2):

`lambda^(i+j+e-1) mu c_ij^(i+j+e)(G) = lambda^(i+j-2) mu^2 c_ij^(i+j+e)(H)`, that is, `c_ij^(i+j+e)(G) = lambda^(-1-e) mu c_ij^(i+j+e)(H)` for all `i, j`.

At least one of `e(G)`, `e(H)` is `e`, so one side is not 0 for some `i, j`. Then the other is not 0 either, so `e(G) = e(H) = e`, and the first deformation terms are proportional. QED

## 6. The corollaries

1. For `n = 1` and `n = 2` the group is determined by its dimension and its cone (`R^2` and the Heisenberg group). Let `n >= 3`. A group quasi-isometric to `L_n` has the cone `L_n` up to isomorphism, by Pansu's theorem. The theorem gives `e = infinity`, so all `c_ij^k` are 0. A finitely generated group quasi-isometric to `L_n` has polynomial growth, so by Gromov's theorem it is virtually nilpotent. A torsion-free nilpotent subgroup of finite index is a lattice in its Malcev completion, which is quasi-isometric to `L_n`.

2. In de Graaf's list `l_{6,18} = L_5`; `l_{6,17}` has in addition `[y_1,y_2] = y_5`, so `e = 2`; `l_{6,15}` has in addition `[y_1,y_2] = y_4`, `[y_1,y_3] = y_5`, so `e = 1`. That these are all is in Cornulier's survey.

3. The Jacobi identity for `a, y_i, y_j` says that `ad(a)` is a derivation: `[y_1,y_3] = [a,[y_1,y_2]] = y_5`, `[y_2,y_3] + [y_1,y_4] = [a,y_5] = y_6`. For three `y`'s all terms are in the span of `y_k` with `k >= 1+2+3+2`, so they vanish. Here `e = 1` and `psi = (c_12^4, c_13^5, c_14^6, c_23^6) = (1, 1, 1-s, s)`. The first entry shows that the factor is 1, so `s = s'`. For rational `s` the structure constants are rational, and Malcev's criterion gives lattices.

4. Write `c_ij` for `c_ij^(i+j+e)`, defined for `i+j+e <= n`, with `c_ij = -c_ji`. The Jacobi identity with `a` is `c_(i,j+1) = c_ij - c_(i+1,j)` for `i+j+1+e <= n`. By induction on `j-i` this determines all `c_ij` from the numbers `c_(k,k+1) = a_k`, `2k+1+e <= n`, and these can be chosen freely. For three `y`'s the terms have index at least `6+2e > n`, so they vanish. By the theorem two such groups are quasi-isometric only if the vectors `(c_ij)` are proportional, that is, the vectors `(a_k)`. If they are proportional with factor `mu`, then `a -> a`, `y_i -> mu y_i` (or its inverse) is an isomorphism.

**Sources.** P. Pansu, Croissance des boules et des geodesiques fermees dans les nilvarietes, Ergodic Theory Dynam. Systems 3 (1983), and Metriques de Carnot-Caratheodory et quasiisometries des espaces symetriques de rang un, Ann. of Math. 129 (1989). X. Xie, Quasiconformal maps on model filiform groups, https://arxiv.org/abs/1308.3027. The observation that the case `n = 4` can be finished without Burgers' equation, once Xie's theorem is used, is due to `ga-qi-referee-3`.
