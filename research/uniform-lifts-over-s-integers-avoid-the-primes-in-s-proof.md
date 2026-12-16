---
rg: 2
id: uniform-lifts-over-s-integers-avoid-the-primes-in-s-proof
kind: route
title: Split each lift into a part prime to S and a part at S; the second part gives almost invariant measures on projective space over K_v, so it is trivial at almost every point
target: uniform-lifts-over-s-integers-avoid-the-primes-in-s
requires:
  - thom-uniform-lifts-along-kazhdan-subgroups
---

`f_n ~ g_n` means `d(f_n,g_n) -> 0`. By finiteness of the class number there is `pi in O` whose prime divisors are exactly the primes in `S`; so `O_S = O[1/pi]`. Put `V_m = (q pi^(-m) O)^r`, `m >= 0`. These are finitely generated groups with union `V`. An ideal `a` prime to `S` satisfies `a + pi^m O = O`, so for every such `a`

**(0)** `V_m / a V_m -> V / a V` is an isomorphism, for every `m >= 0`.

## 1. Two facts on finite abelian groups

Let `B` be a finite abelian group acting on a finite set `X`. For a character `chi` let `mu(chi)` be the dimension of the `chi`-isotypic part of `C^X`, divided by `|X|`. This is a probability measure on the dual group, the *spectral measure*.

**(1.1)** Let two actions `E_1, E_2` of `B` on `X` satisfy `d(E_1(b),E_2(b)) <= eps` for all `b`. Then the sum of `|mu_1(chi) - mu_2(chi)|` over all `chi` is at most `4 eps`. Let `J` be the average of `E_2(b) E_1(b)^(-1)` over `b in B`, an operator on `C^X`. Then `J E_1(c) = E_2(c) J`. In the normalized Hilbert--Schmidt norm `||J - 1||^2 <= 2 eps`, because a permutation that moves a proportion `delta` of the points satisfies `||p - 1||^2 = 2 delta`. On the kernel of `J` the operator `J - 1` is `-1`, so this kernel has dimension at most `2 eps |X|`. `J` maps the `chi`-part for `E_1` to the `chi`-part for `E_2`. So the sum of the positive parts of `mu_1(chi) - mu_2(chi)` is at most `2 eps`. Both measures have mass 1, so the sum of the negative parts is the same.

**(1.2)** Let `B'` be a subgroup of `B` and let `beta` be the mass of the characters that are not trivial on `B'`. Then at most `2 beta |X|` points of `X` are not fixed by `B'`. The number of `B'`-orbits is `(1 - beta)|X|`, and every orbit of a point that is not fixed has at least two points.

## 2. The lifts of the finitely generated pieces, and their two parts

Let the assumptions of item 1 hold. `Y` is countable, as `Lambda` is. For `s in Y` let `k(s) >= 1` be such that `g_s` and its inverse have entries in `pi^(-k(s)) O`; so `g_s V_j` lies in `V_(j+k(s))` for all `j`.

By (c) there is for every `m` a lift `D_n^m : V_m -> Sym(X_n^m)` of `y(V_m)` along `P`. Let `s in Y`, `k = k(s)`, `m >= k`. The maps `y(g_s u) -> D_n^m(g_s u)` and `y(g_s u) -> rho_n(s) D_n^m(u) rho_n(s)^(-1)`, `u in V_(m-k)`, are both lifts of `y(g_s V_(m-k))` along `P`; for the second one conjugate back and use that `s` normalizes `P`. By (d) they are uniformly close on `V_(m-k)`.

So for every fixed `m` finitely many given statements of the following kinds hold up to an error that tends to 0 with `n`. Hence we can choose `m = m(n) -> infinity` so slowly that for `D_n = D_n^(m(n))`, on enlargements `X_n^+` with `|X_n^+|/|X_n| -> 1`:

- (2.1) `D_n(u) ~ rho_n(y(u))` for every fixed `u in V`;
- (2.2) `sup d([D_n(u), rho_n(p)],1) -> 0` over `u in V_m`, for every fixed `p in P`;
- (2.3) `sup d(rho_n(s) D_n(u) rho_n(s)^(-1), D_n(g_s u)) -> 0` over `u in V_(m-k(s))`, for every fixed `s in Y`.

The group `D_n(V_m)` is finite. Let `M >= 1` be an integer such that `D_n` is trivial on `M V_m`. Write `M O = a b` with `a` prime to `S` and `b` a product of primes in `S`. Choose `e in O` with `e = 1` modulo `a` and `e = 0` modulo `b`. Put

`D'_n(u) = D_n(eu)`, `D''_n(u) = D_n((1-e)u)`.

These are actions of `V_m` that commute, and `D_n = D'_n D''_n`. `D'_n` is trivial on `a V_m`, because `ea` lies in `ab`, and `D''_n` is trivial on `b V_m`. The statements (2.2) and (2.3) hold for `D'_n` and for `D''_n`, because multiplication by `e` and `1 - e` preserves every `V_j` and commutes with `g_s`.

## 3. The part at S is trivial at almost every point

**(3.1)** The proportion of points of `X_n^+` that are not fixed by `D''_n(V_j)`, with `j = floor(m/2)`, tends to 0.

*Characters.* Let `K_S` be the product of the `K_v`, `v in S`, and `Vbar_j` the closure of `V_j` in `K_S^r`. This is the product over `v in S` of `(q pi^(-j) O_v)^r`. As `b` is a product of primes in `S`, `V_m/bV_m` is `Vbar_m / b Vbar_m`. Fix for each `v in S` a nontrivial additive character of `K_v`, and let `psi` be their product on `K_S`. Every character of `V_m/bV_m` is the restriction of `u -> psi(w.u)` for some `w in K_S^r`, which we write `chi_w`. Let `L` be the group of `w` for which `psi(w.u) = 1` on `Vbar_0`. It is a product of compact open subgroups `L_v` of `K_v^r`, and the same group for `Vbar_j` is `pi^j L`. So `w` is determined modulo `pi^m L`, and `chi_w` is trivial on `V_j`, `j <= m`, if and only if `w in pi^j L`.

Let `mu_n` be the spectral measure of `D''_n`. Fix `v in S`. For `0 <= j <= m` let `Omega_j` be the set of the `chi_w` with `w_v` not in `pi^j L_v`, and `beta(j) = mu_n(Omega_j)`. This is well defined, and `beta(j)` does not decrease with `j`. The mass of the characters that are not trivial on `V_j` is at most the sum of the `beta(j)` over `v in S`. By (1.2) it is enough to prove that `beta(floor(m/2)) -> 0` for every `v`.

*Almost invariance.* Let `s in Y`, `k = k(s)`, and enlarge `k` so that `g_s^T` and its inverse map `pi^j L_v` into `pi^(j-k) L_v` for all `j`. The actions `u -> rho_n(s) D''_n(u) rho_n(s)^(-1)` and `u -> D''_n(g_s u)` of `V_(m-k)` are uniformly close. Their spectral measures are the images of `mu_n` under `chi_w -> chi_w` and `chi_w -> chi_(g_s^T w)`, restricted to `V_(m-k)`. By (1.1) these two images differ by `o(1)` in total variation. On `V_(m-k)` the vector `w` matters modulo `pi^(m-k) L`.

*A window.* Let `t = floor(m^(1/3))`. For large `n` there are at least `t` disjoint intervals `[j-t, j+t]` between `m/2` and `m - t`, and `beta` takes values in `[0,1]` and is monotone. So there is `j = j(n)` with `m/2 <= j - t`, `j + t <= m - t` and `beta(j+t) - beta(j-t) <= 1/t`.

*The limit.* Suppose that `beta(floor(m/2)) >= c > 0` for infinitely many `n`; we pass to these `n`. Then `beta(j) >= c`. Let `f` be a locally constant function on the projective space of `K_v^r`. There is `delta > 0` such that `f([w+z]) = f([w])` whenever `|z| <= delta |w|`. If `w_v` is not in `pi^j L_v`, then `|w_v|` is at least a constant times `|pi|_v^j`, while for `z in pi^(m-k) L_v` the norm is at most a constant times `|pi|_v^(m-k)`. As `m - j >= 2t` tends to infinity, `f([w_v])` depends for large `n` only on the restriction of `chi_w` to `V_(m-k)`, if `chi_w in Omega_j`. So the function `Phi(chi_w) = f([w_v])` on `Omega_j`, and 0 outside, factors through this restriction, and by almost invariance

`integral Phi(chi_w) dmu_n = integral Phi(chi_(g_s^T w)) dmu_n + o(1)`.

If `chi_w` is in `Omega_(j-k)`, then `g_s^T w_v` is not in `pi^j L_v`; if `chi_w` is not in `Omega_(j+k)`, then `g_s^T w_v` is in `pi^j L_v`. So on the right side we may replace the condition `g_s^T w_v not in pi^j L_v` by `chi_w in Omega_j`, with an error of at most `(beta(j+k) - beta(j-k)) sup|f| = o(1)`. Divide by `beta(j) >= c`. Choose a representative `w` for every character. Then the images `lambda_n` under `chi_w -> [w_v]` of the measures `mu_n`, restricted to `Omega_j` and normalized, satisfy

`integral f dlambda_n - integral f([g_s^T w]) dlambda_n([w]) -> 0`

for every locally constant `f` and every `s in Y`. The projective space is compact, so a subsequence of `lambda_n` converges to a probability measure that is invariant under all `g_s^T`. This contradicts the assumption, and proves (3.1).

## 4. Good lifts exist

By (3.1), `D'_n` and `D_n` are uniformly close on `V_j`, `j = floor(m/2)`. `D'_n` is trivial on `aV_m`. By (0) it defines an action `T_n` of `V/aV`, and so of `V`, with `T_n = D'_n` on `V_m`. We check the three conditions. A fixed `u in V` lies in `V_j` for large `n`, so `T_n(u) = D'_n(u) ~ D_n(u) ~ rho_n(y(u))`. The set `T_n(V)` is `D'_n(V_m)`, which is contained in `D_n(V_m)`, so (2.2) gives the second condition. The third holds by construction. This proves item 1.

## 5. Uniqueness

Let `T_n` and `T'_n` be good lifts for the two sides of (d), trivial on `aV` and `a'V`. By (0) with `m = 0` every class of `V/aa'V` contains an element of `V_0`. So the supremum over `V` in (d) is the supremum over `V_0`. The restrictions of `T_n` and `T'_n` to `V_0` are lifts of the finitely generated group `y(V_0)`, and (d) applies. This is item 2.

## 6. Inheritance

Let the assumptions of item 3 hold. Choose `D_n` for `(P,V)` with (2.1) and (2.2), as in Section 2; the set `Y` is not needed. Let `T_(i,n)` be a good lift of `(P_i,V'_i)`, trivial on `a_i V'_i`, and let `P'_i` be an infinite Kazhdan group with `y(V_i) <= P'_i <= P` and `P'_i <= P_i`; then `y(V_i)` is central in `P'_i`. For fixed `m`, the lift `D_n^m` restricted to the intersection `V_(i,m)` of `V_i` and `V_m`, and `T_(i,n) j_i`, are lifts of the same finitely generated central subgroup of `P'_i`. So they are uniformly close by (d), and we may choose `m(n)` so slowly that `D_n ~ T_(i,n) j_i` uniformly on `V_(i,m)` for each `i`.

Write `M O = a b` for `D_n` as in Section 2, where now `M` is chosen such that also `T_(i,n) j_i` is trivial on `M V_(i,m)` for all `i`. Let `e` be as there. For `u in V_(i,m)` the element `(1-e)u` satisfies `D''_n(u) = D_n((1-e)u) ~ T_(i,n) j_i((1-e)u)`, uniformly in `u`. We claim that the right side is the identity. `T_(i,n) j_i` is trivial on `a_i V_i`, so by (0) it factors through `V_(i,m)/a_i V_(i,m)`. It is also trivial on `ab V_(i,m)`, hence on `(ab + a_i) V_(i,m)`. The ideal `ab + a_i` contains `a_i`, so it is prime to `S`. It contains `ab`, so it divides `ab`, and hence it divides `a`. So it contains `a`, and `1 - e` is in `a`. This proves the claim.

So `D''_n ~ 1` uniformly on each `V_(i,m)`, hence uniformly on `V_m`, which is the direct sum of the `V_(i,m)`. Now Section 4 applies, with `V_m` in place of `V_j`.

## 7. Two examples of the condition

Let `v in S`, and let `lambda` be a probability measure on the projective space of `E = K_v^2`, or of `E`, the dual of the symmetric tensors of degree 2 in `K_v^2`, that is invariant under the transposed actions of `[1,c;0,1]` and `[1,0;c,1]` for all `c in N O_S`. As `N O_S` is dense in `K_v` and the action on measures is continuous, `lambda` is invariant for all `c in K_v`. As a representation of `SL_2`, `E` is irreducible of dimension 2 or 3, because `K_v` has characteristic 0. Let `u_c` be one of the two unipotent groups. For `w != 0` the vector `u_c w` is a polynomial in `c` whose coefficient of highest degree is fixed by `u_c`: compare `u_(c+c') w = u_(c') u_c w`. The fixed vectors form a line `l`. So `[u_c w]` tends to `l` as `|c|_v -> infinity`, for every `w != 0`. For continuous `f` we get `integral f dlambda = integral f([u_c w]) dlambda -> f(l)`, so `lambda` is the point mass at `l`. The two unipotent groups fix different lines. This is a contradiction.
