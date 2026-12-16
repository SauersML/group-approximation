---
rg: 2
id: wreath-over-central-quotient-is-hyperlinear-proof
kind: route
title: Cut a sofic model of G by a spectral projection of C near the trivial character, and let the lamps read random blocks along C
target: wreath-over-central-quotient-is-hyperlinear
requires: []
---

**Conventions.** `tau` is the normalized trace, `|x|_2 = tau(x* x)^(1/2)`, and `|x|` is the operator norm. Fix a free ultrafilter
on the positive integers. `W = A wr H` consists of the pairs `(a,h)` with `a` in the direct sum `A^(H)`, `h` in `H`, and
`(a,h)(a',h') = (a (h.a'), h h')`, where `(h.a')_(hx) = a'_x`.

**Criterion.** `W` is hyperlinear if for every finite `T` in `W` and every `kappa > 0` there are a tracial ultraproduct `N` of matrix
algebras and a map `Psi` from `W` to the unit ball of `N` with `Psi(1) = 1`, `|Psi(w)Psi(w') - Psi(ww')|_2 <= kappa` and
`|Psi(w)Psi(w)* - 1|_2 <= kappa` for `w, w'` in `T`, and `tau(Psi(w)) = 0` for `w != 1` in `T`. Indeed, lift to contractions in the matrix algebras and
replace the matrix of each `w` in `T` by a unitary `u_w` from its polar decomposition. As `|1-t| <= |1-t^2|` on `[0,1]`, this moves
it by at most `kappa + o(1)` in `|.|_2`. So `|u_w u_(w') - u_(ww')|_2 <= 4 kappa + o(1)` if `w, w', ww'` are in `T`, and
`|tau(u_w)| <= kappa + o(1)` for `w != 1` in `T`. Every finite subset of `W` can be taken as `T`, so this is the usual definition.

**Models.** Since `G` is sofic, there are finite sets `V_n` and maps `sigma_n : G -> Sym(V_n)` such that for all `g, g'` in `G` the
proportion of `v` with `sigma_n(g)sigma_n(g')v = sigma_n(gg')v` tends to 1, and for `g != 1` the proportion of fixed points of
`sigma_n(g)` tends to 0. Since `A` is hyperlinear, there are maps `theta_n : A -> U(d_n)` with `theta_n(1) = 1` that are
asymptotically multiplicative in `|.|_2` and satisfy `tau(theta_n(a)) -> 0` for `a != 1`. Let `B_n` be the tensor product of
copies `(M_(d_n))_w` of `M_(d_n)`, one for each `w` in `V_n`. For `m` in `M_(d_n)` write `m_w` for its copy in factor `w`. Let `N~` be the
tracial ultraproduct of the matrix algebras `M_(V_n) (x) B_n`, and let `M` be the ultraproduct of the `M_(V_n) (x) 1` inside it. The
permutation matrices of the `sigma_n(g)` define an exact homomorphism `sigma : G -> U(M)` with `tau(sigma(g)) = 0` for `g != 1`.

**Data for a window.** Fix a finite set `T` in `W` and `kappa > 0`. Choose a section `l : H -> G` of the quotient map with `l(1) = 1`,
and write `l(h)l(k) = l(hk)c(h,k)` with `c(h,k)` in `C`. Let `E` be a finite subset of `H` containing 1, the `H`-coordinates of `T` and
of `TT`, and the supports of the `A^(H)`-coordinates of `T` and `TT`. Let `C_0` be the finite set of all `c(h,k)` with `h, k` in `E`.

*The projection `P`.* Let `eps > 0`. By the trace condition, `sigma(C)` generates a copy of the von Neumann algebra `L(C)`, which is
`L^infinity` of the compact dual group `C^` with Haar measure. The set `U` of characters `chi` with `|chi(c) - 1| < eps` for all `c` in
`C_0` is open and contains the trivial character, so it has positive measure. Let `P` be the projection in `L(C)` given by the
indicator function of `U`. Then `tau(P) > 0`, `P` commutes with `sigma(G)` because `C` is central, and
`|(sigma(c) - 1)P| <= eps` for `c` in `C_0`.

*A polynomial.* Let `delta > 0`. There is a finite sum `q = sum_(c in Q) q_c sigma(c)`, `Q` a finite subset of `C`, with
`|P - q|_2 <= delta`.

*The blocks.* Let `eta > 0`. Since `C` is abelian, hence amenable, there is a finite nonempty set `F` in `C` with
`sum_(c in Q u C_0) |F /\ Fc^-1| / |F| <= eta`, where `/\` is the symmetric difference. For a linear order on `V_n` let `b_n(v)` be the smallest
element of `{sigma_n(f)v : f in F}`. For most `v` (a proportion tending to 1) the points `sigma_n(f)v`, `f` in `F u Fc^-1`, are
distinct, and `sigma_n(f)sigma_n(c)^-1 v = sigma_n(fc^-1)v` for `f` in `F`. For such `v` and a uniformly random order, the smallest
element of the union `{sigma_n(f)v : f in F u Fc^-1}` lies in the common part with probability `|F n Fc^-1| / |F u Fc^-1|`, and then
`b_n(sigma_n(c)^-1 v) = b_n(v)`. So the expected proportion of `v` with `b_n(sigma_n(c)^-1 v) != b_n(v)` is at most
`|F /\ Fc^-1|/|F| + o(1)`. Summing over `c`, we can fix for every `n` an order such that for every `c` in `Q u C_0`

(1)  the proportion of `v` with `b_n(sigma_n(c)^-1 v) != b_n(v)` is at most `eta + o(1)`.

(2)  If `x != y` in `H`, then `b_n(sigma_n(l(x))^-1 v) != b_n(sigma_n(l(y))^-1 v)` for most `v`.

For (2), equality means `sigma_n(f)sigma_n(l(x))^-1 v = sigma_n(f')sigma_n(l(y))^-1 v` for some `f, f'` in `F`. For most `v` this says that
`f l(x)^-1` and `f' l(y)^-1` act equally at `v`. These are different elements of `G`, because their images in `H` are `x^-1` and `y^-1`.
So for each of the finitely many pairs `(f,f')` it happens only for a proportion of `v` that tends to 0.

**The lamps.** For `x` in `H` and `a` in `A` let `s_x(a)` be the element of `N~` represented by the block diagonal unitaries

`sum_v e_vv (x) theta_n(a)_(b_n(sigma_n(l(x))^-1 v))`.

For fixed `x` this is a homomorphism in `a`. By (2), for `x != y` the elements `s_x(a)` and `s_y(a')` commute, since for most `v` they use
different tensor factors. So `s(a) = prod_x s_x(a_x)` defines a homomorphism `s : A^(H) -> U(N~)`.

(3)  `E_M(s(a)) = 0` for `a != 1`, where `E_M` is the trace-preserving conditional expectation onto `M`.

Indeed, for most `v` the tensor factors used by the `x` in the support of `a` are distinct, so the partial trace over `B_n` of the block
at `v` is the product of the numbers `tau(theta_n(a_x))` over the support, which tends to 0.

(4)  For `c` in `Q u C_0`, `x` in `H`, `a` in `A`: `|sigma(c)s_x(a)sigma(c)* - s_x(a)|_2 <= 2 eta^(1/2)`.

Conjugation by `sigma_n(c)` replaces the block at `v` by the block at `sigma_n(c)^-1 v`. As `c` is central, for most `v` the factor used there is
`b_n(sigma_n(c)^-1 v')` with `v' = sigma_n(l(x))^-1 v`. By (1) it differs from `b_n(v')` for a proportion at most `eta + o(1)` of `v`, and
the difference of two unitaries has norm at most 2.

(5)  For `h, x` in `E`, `a` in `A`: `|sigma(l(h))s_x(a)sigma(l(h))* - s_(hx)(a)|_2 <= 2 eta^(1/2)`.

The block at `v` on the left uses the factor `b_n(sigma_n(l(x))^-1 sigma_n(l(h))^-1 v)`. Since `l(h)l(x) = l(hx)c` with `c = c(h,x)` in `C_0`, this
is `b_n(sigma_n(c)^-1 v')` for most `v`, with `v' = sigma_n(l(hx))^-1 v`. Conclude as in (4).

**The map.** Put `N = P N~ P` with trace `tau_P = tau/tau(P)`. The projection `P` lifts to projections `P_n` in the matrix algebras, so `N`
is a tracial ultraproduct of matrix algebras. Define

`Psi(a,h) = P s(a) sigma(l(h)) P`.

*Traces.* `Psi(1) = P` is the unit of `N`. We have `tau(Psi(a,h)) = tau(s(a) sigma(l(h)) P)`. If `a != 1`, this is
`tau(E_M(s(a)) sigma(l(h)) P) = 0` by (3), since `sigma(l(h))P` lies in `M`. If `a = 1` and `h != 1`, then `P` is a `|.|_2`-limit of
linear combinations of the `sigma(c)`, `c` in `C`, and `tau(sigma(l(h))sigma(c)) = 0` because `l(h)c != 1`. So the trace is 0.

*Almost commuting with `P`.* Let `m` be the largest size of a support of an `A^(H)`-coordinate in `T`, and let `y = s(a)sigma(l(h))` with
`(a,h)` in `T`. `P` commutes with `sigma(l(h))`. By (4) and `|P - q|_2 <= delta`,

`|[P,y]|_2 = |[P,s(a)]|_2 <= 2 delta + 2 m eta^(1/2) sum_(c in Q) |q_c| =: beta`.

*Products.* Let `(a,h), (a',h')` be in `T`, with `y, y'` as above. Then `|P y P y' P - P y y' P|_2 <= beta`. By (5), applied to the at most `m`
factors of `s(a')`, `|y y' - s(a (h.a')) sigma(l(h))sigma(l(h'))|_2 <= 2 m eta^(1/2)`. Finally
`sigma(l(h))sigma(l(h')) = sigma(l(hh'))sigma(c(h,h'))` and `|(sigma(c(h,h')) - 1)P| <= eps`. In the norm `|.|_(2,P)` of `N`, which is
`tau(P)^(-1/2) |.|_2`, we get

`|Psi(a,h)Psi(a',h') - Psi((a,h)(a',h'))|_(2,P) <= tau(P)^(-1/2) (beta + 2 m eta^(1/2)) + eps`.

*Unitarity.* `|P y P y* P - P|_2 = |P [P,y] y* P|_2 <= beta`, up to sign of the commutator. So
`|Psi(w)Psi(w)* - 1|_(2,P) <= tau(P)^(-1/2) beta` for `w` in `T`.

**Choice of constants.** First take `eps = kappa/2`. This fixes `U`, `P` and `tau(P) > 0`. Then choose `delta` with
`2 delta tau(P)^(-1/2) <= kappa/8`. This fixes `q` and `Q`. Then choose `eta` so small that
`2 m eta^(1/2) (1 + sum_c |q_c|) tau(P)^(-1/2) <= kappa/8`, and then `F`. All errors are at most `kappa`. By the criterion `W` is
hyperlinear. QED

**Where soficity of `G` is used.** The lamps must read a point `v` of a finite set and the block of `v` along `C`. The projection `P` is not
diagonal, and in general the model of `G/C` obtained is not a permutation model. So the argument does not show that `G/C` is
sofic.

**Where centrality of `C` is used.** It is essential for `P` to commute with `sigma(G)`. It is also used in (4), where normality of
`C` would be enough after enlarging the finite set in the choice of `F`.
