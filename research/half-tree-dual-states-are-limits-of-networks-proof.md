---
rg: 2
id: half-tree-dual-states-are-limits-of-networks-proof
kind: route
title: Cut every edge by putting a finite piece of a half-tree on one side and its mirror image under Tomita's conjugation on the other
target: half-tree-dual-states-are-limits-of-networks
requires: []
---

Inner products are linear in the second variable. `U_g` is the unitary on `H` that implements translation by `g`; it fixes `Omega`. For a set `C` of vectors `[C]` is its closed linear span.

## 1. Networks

Let `s` be `a` or `b`. The pairing of `B_s^op` and `B_s` is nondegenerate. So a functional `f` on `B_s` has a unique `f#` in `B_s^op` with `f(x) = <f#, x>`, and a functional `f` on `B_s^op` has a unique `f#` in `B_s`
with `f(y^op) = <y^op, f#>`. If `R` is a matrix algebra and `rho` a positive functional on `R (x) B_s^op`, write `rho(r (x) y^op) = Tr(y T(r))`; then `T : R -> B_s` is completely positive, and `r -> rho(r (x) .)# = sigma_s^(-1/2) T(r) sigma_s^(-1/2)` is
completely positive too. The same holds with `B_s` and `B_s^op` exchanged. The functional `Tr(sigma_s .)` goes to `1` in both cases.

Let `D` be a finite connected set of sites, `r` in `D`, and `x_g` in `M_d` for `g` in `D`. Working inwards to the root `r`, define for `g` in `D`, `g != r`, with parent `v` and `g = vt`, `t` in `S`, the element `Z_g = f#` of `B_t`, where `f` is the functional on `B_(t^(-1))`

`f(y) = omega(x_g (x) y (x) (product over u != t^(-1) of Z_(gu)))`, with `Z_(gu) = 1` if `gu` is not in `D`.

Let `phi_omega` of the product of the `x_g` be `omega(x_r (x) (product over u of Z_(ru)))`.

- *Positive and consistent.* For `t` in `S` let `E_t : M_d (x) (product over u != t^(-1) of B_u) -> B_t`, `r -> omega(r (x) .)#`. It is unital and completely positive. On `A_D` the functional `phi_omega` is `omega` composed with the maps `E_t`, each tensored with identities; so it is positive and unital. If `x_g = 1`
  and all `Z_(gu) = 1`, then `f` is the marginal and `Z_g = 1`; so larger `D` give the same value.
- *The root does not matter.* Move it from `r` to a neighbour `w = rt`. Let `f_r` be the functional on `B_t` given by everything on the side of `r`, and `f_w` the one on `B_(t^(-1))` given by everything on the side of `w`. The two values are `f_r(f_w#)` and `f_w(f_r#)`. Both are the pairing of `f_r#` and `f_w#`.

So `phi_omega` is a state, and it is translation-invariant.

## 2. Supports

Let `s` be `a` or `b`, `N = N(K_s)`. By duality `N' = N(F - K_s) = U_s N(K_(s^(-1))) U_s^*`. Let `p` in `N` be the projection onto `[N' Omega]`, `q` in `N'` the projection onto `[N Omega]`, and `e = pq`. A projection of `N` that fixes `Omega` is at least `p`, and one of `N'` is at least `q`.

*Restriction to `eH` is faithful on `pNp` and on `qN'q`.* Let `z` be the central support of `p` in `N`. It is in `N` and `N'` and fixes `Omega`, so it is `1` on `[N N' Omega] = H`. If `c` is in `qN'q` and `cp = 0`, then `c N p H = N c p H = 0`, so `cz = 0` and `c = 0`. The other case is the same.

On `eH` the algebra `pNp` has the commutant `qN'q`, and `Omega` is cyclic for both, because `pN Omega` is dense in `p[N Omega] = eH` and `qN' Omega` in `q[N' Omega] = eH`. Let `S_0 = J Delta^(1/2)` be the closure on `eH` of `x Omega -> x^* Omega`, `x` in `pNp`, with modular conjugation `J`. We
write `Je` for the antilinear map that is `J` on `eH` and `0` on the complement of `eH`.

## 3. The vertex states

For `j >= 1` let `X` be the part of `K_s` in the ball of radius `j`, and `p_j` the support projection of the density matrix of `phi` on `A_X`. Let `B_s = p_j A_X p_j`, a matrix algebra with unit `p_j`, and `sigma_s` the density matrix of `phi` on it, which is faithful. We write `p_j` also for `pi(p_j)`. It fixes `Omega`, so
`p_j >= p`. The `p_j` decrease with `j` to a projection `p'` of `N`, `p' >= p`.

For `y` in `B_s` let `m(y)` be the element of `qN'q` that is `J p pi(y)^* p J` on `eH`. By section 2 it exists and is unique, and `y^op -> m(y)` is completely positive with `m(p_j) = q`. Define

- `i_s : B_s -> N(K_s)`, `i_s(x) = pi(x) + phi(x)(1 - p_j)`,
- `i_(s^(-1)) : B_s^op -> N(K_(s^(-1)))`, `i_(s^(-1))(y^op) = U_s^* [m(y) + phi(y)(1 - q)] U_s`.

Both are unital and completely positive. The four algebras `N(K_t)`, `t` in `S`, and `pi(M_d)` at the site `1` commute, because they belong to different sites. So

`omega_j(x (x) (product of z_t)) = < Omega, pi(x) (product over t of i_t(z_t)) Omega >`

is a state. Its marginals are right: `<Omega, i_s(x) Omega> = phi(x)`, and `<Omega, m(y) Omega> = <Omega, J p pi(y)^* Omega> = <p pi(y)^* Omega, Omega> = phi(y)`. So `omega_j` is a vertex state.

## 4. One edge

Let `L^2(B_s)` be `B_s` with the inner product `Tr(x^* y)`, `J_0(x) = x^*`, and `W : L^2(B_s) -> H` the isometry `W(x sigma_s^(1/2)) = pi(x) Omega`, with range `H_j` in `qH`. Put `C_j = W J_0 W^*`, an antilinear contraction on `H`. It vanishes on the complement of `H_j`, so `C_j = C_j q`.

*Outward along `s`.* Let `X` be in `N`, and `f(y^op) = <Omega, [m(y) + phi(y)(1 - q)] X Omega>`. Put `E = f#` in `B_s`. As `X Omega` is in `qH` and `m(y)` commutes with `p`, `f(y^op) = <Omega, m(y) xi>` with `xi = p X Omega = e X Omega`. This is
`<Omega, J p pi(y)^* p J xi> = <J xi, pi(y) Omega> = <J xi, W(y sigma^(1/2))> = <J_0(y sigma^(1/2)), J_0 W^* J xi>`. By definition it is also `Tr(sigma^(1/2) y sigma^(1/2) E) = <J_0(y sigma^(1/2)), E sigma^(1/2)>`. Hence

`i_s(E) Omega = pi(E) Omega = C_j J e X Omega`. (4a)

*Outward along `s^(-1)`.* Let `X` be in `N'`, and `f(x) = <Omega, X i_s(x) Omega> = <Omega, X pi(x) Omega>` on `B_s`. Put `E^op = f#`. Then `Tr(sigma^(1/2) E sigma^(1/2) x) = <X^* Omega, W(x sigma^(1/2))>`, so `J_0(E sigma^(1/2)) = W^* X^* Omega`. The map `X -> E` commutes with `*`, so
`E^* sigma^(1/2) = J_0 W^* X Omega`, that is `pi(E^*) Omega = C_j X Omega`. As `X Omega` is in `pH`, `C_j X Omega = C_j q X Omega = C_j e X Omega`. Hence

`i_(s^(-1))(E^op) Omega = U_s^* m(E) Omega = U_s^* J p pi(E^*) Omega = U_s^* J e C_j e X Omega`. (4b)

**Lemma.** `C_j xi -> J xi` for every `xi` in `eH`, as `j` grows.

*Proof.* In this proof `H + H` is a real Hilbert space with the real part of the inner product. Let `Gamma` be the closure of all `(x Omega, x^* Omega)`, `x` in `N`. For `x` in `N`

`x Omega = pxp Omega + (1-p)xp Omega`, `x^* Omega = (pxp)^* Omega + (1-p)x^*p Omega`.

The blocks `pxp`, `(1-p)xp` and `px(1-p)` of `x` can be chosen freely, and `(1-p)N Omega` is dense in `(1-p)qH`. So `Gamma` is the orthogonal sum of the graph of `S_0` in `eH + eH` and of all of `(1-p)qH + (1-p)qH`. As `p'` commutes with `p` and `q`, `Gamma' = Gamma n (p'H + p'H)` is the sum of the graph of `S_0` and `(p'-p)qH + (p'-p)qH`, and
`p' + p'` maps `Gamma` onto `Gamma'`.

Let `S_j` be the map `x Omega -> x^* Omega`, `x` in `pi(B_s)`, on `H_j`. It is well defined, because `sigma_s` is faithful, and closed, because `H_j` has finite dimension. Its polar decomposition is `C_j Delta_j^(1/2)`, where `Delta_j^(1/2)` is `v -> sigma_s^(1/2) v sigma_s^(-1/2)` carried over by `W`. Let `Gamma_j` be its graph, `P_j` and
`P'` the orthogonal projections onto `Gamma_j` and `Gamma'`. We show `P_j -> P'` strongly.

- *Every element of `Gamma'` is a limit of elements of `Gamma_j`.* If `x` is in `pi(A_Y)` for a finite `Y` in `K_s`, then for large `j` the pair `(p_j x p_j Omega, p_j x^* p_j Omega)` is in `Gamma_j`, and it converges to `(p' x Omega, p' x^* Omega)`. By Kaplansky's density theorem in the strong* form such pairs `(x Omega, x^* Omega)` are dense in `Gamma`, so these
  limits are dense in `Gamma'`.
- *A weak limit of a bounded sequence of elements of `Gamma_j` is in `Gamma'`.* It is in `Gamma`, because `Gamma_j` is contained in `Gamma`, and in `p'H + p'H`, because `Gamma_j` is in `p_jH + p_jH` and `p_j -> p'` strongly.
- *Conclusion.* Let `w` be in `H + H` and `u` a weak limit point of `P_j w`. Then `u` is in `Gamma'`. For `u'` in `Gamma'` take `u_j` in `Gamma_j` with `u_j -> u'`. From `Re<w - P_j w, u_j> = 0` we get `Re<w - u, u'> = 0`. So `u = P'w`, and `P_j w -> P'w` weakly. Then `|P_j w|^2 = Re<w, P_j w> -> |P'w|^2`, so the convergence is strong.

Let `Q_j` be the projection onto `H_j`, `R_j = (1 + Delta_j)^(-1) Q_j` and `G_j = (R_j - R_j^2)^(1/2)`. Then `P_j(xi, 0) = (R_j xi, C_j G_j xi)`. Let `G = Delta^(1/2)(1 + Delta)^(-1)` on `eH` and `G = 0` on its complement. The projection `P'` sends `(xi, 0)` to `((1 + Delta)^(-1) xi, J G xi)` for `xi` in `eH`, to `(xi, 0)` for `xi` in `(p'-p)qH`, and to `0` for `xi` orthogonal to both. So `R_j`
converges strongly to an operator `R` that is `(1 + Delta)^(-1)`, `1` and `0` on these three parts. By continuous functional calculus `G_j -> (R - R^2)^(1/2) = G` strongly. For `eta` in `eH`

`C_j G eta = C_j G_j eta + C_j (G - G_j) eta -> J G eta`.

The range of `G` is dense in `eH`, and `|C_j| <= 1`. QED

By the lemma the linear contractions `C_j J e` and `J e C_j e` both converge strongly to `e`. (4c)

## 5. The whole tree

Let `D` be finite, connected, with root `1`, and `x_g` in `M_d`. For `g` in `D`, `g != 1`, let `v` be the parent and `g = vt`. Let `N_g = N(v K_t)`, the algebra of the half-tree beyond `g`, and `r_g` the smallest projection of `N_g` that fixes `Omega`. If `t = s` is `a` or `b`, then `r_g = U_v p U_v^*`; if `t = s^(-1)`, then `r_g = U_g q U_g^*`, because `v K_t = g(F - K_s)`.
If `c` is a child of `g != 1`, then `r_c` is in `N_g` and fixes `Omega`, so `r_c >= r_g`.

Let `Z_g^j` be the elements of section 1 for `omega_j`, `Y_g^j = U_v i_t(Z_g^j) U_v^*` in `N_g`, and `X_g^j = pi(x_g at g) (product over the children c of g of Y_c^j)`. For `g != 1` it is in `N_g`; `X_1^j` is only in `pi(A)''`. The maps `E_t` and `i_t` are unital and completely positive, so all these operators are bounded independently of `j`.

*One step.* Put `X' = U_g^* X_g^j U_g`.

- `t = s`. The functional of section 1 is `f(y^op) = <Omega, i_(s^(-1))(y^op) X' Omega> = <Omega, [m(y) + phi(y)(1 - q)] X Omega>` with `X = U_s X' U_s^* = U_v^* X_g^j U_v` in `N(K_s)`. By (4a), `Y_g^j Omega = U_v (C_j J e) U_v^* X_g^j Omega`.
- `t = s^(-1)`. Here `f(x) = <Omega, X' i_s(x) Omega>` with `X'` in `N(F - K_s)`. As `U_v U_s^* = U_g`, (4b) gives `Y_g^j Omega = U_g (J e C_j e) U_g^* X_g^j Omega`.

Suppose `X_g^j Omega -> P_g Omega` for some `P_g` in `N_g`. By (4c) `Y_g^j Omega` converges to `U_v e U_v^* P_g Omega` or `U_g e U_g^* P_g Omega`. In the first case `U_v^* P_g Omega` is in `[N Omega] = qH`, in the second `U_g^* P_g Omega` is in `[N' Omega] = pH`. So in both cases

`Y_g^j Omega -> r_g P_g Omega = r_g P_g r_g Omega`. (5a)

*Induction.* Define `P_g = pi(x_g at g) (product over the children c of r_c P_c r_c)`. Then `X_g^j Omega -> P_g Omega` for all `g` in `D`. This is clear for leaves. If it holds for the children of `g`, then `Y_c^j Omega -> r_c P_c r_c Omega` by (5a). The operators `Y_c^j` and `P~_c = r_c P_c r_c` for different children belong to different half-trees and commute. So for two
children `Y_1 Y_2 Omega - P~_1 P~_2 Omega = Y_1 (Y_2 - P~_2) Omega + P~_2 (Y_1 - P~_1) Omega -> 0`, and similarly for three or four. Multiply by `pi(x_g at g)`.

*The supports drop out.* Let `Pi_g = pi(product of the x_c, c in D beyond or equal to g)`. Then `r_g P_g r_g = r_g Pi_g r_g` for `g != 1`. For leaves this is clear. If it holds for the children, then `r_g P_g r_g = r_g pi(x_g at g) (product of r_c Pi_c r_c) r_g`. Each `r_c` commutes with `pi(x_g at g)` and with the algebras of the other children, and `r_g r_c = r_c r_g = r_g`. So the
outer `r_c` are absorbed in the two `r_g`. At the root the `r_c` commute with `pi(x_1 at 1)` and with the algebras of the other children, and they fix `Omega`. Hence

`phi_(omega_j)(product of the x_g) = <Omega, X_1^j Omega> -> <Omega, P_1 Omega> = <Omega, pi(product of the x_g) Omega> = phi(product of the x_g)`.

Products span the local algebra, so `phi_(omega_j) -> phi` in the weak* topology.

## 6. The consequence and the class

The larger site algebra is `M_d (x) M_k` with finite `k`. If a state `phi` of energy `e(h)` had an extension with half-tree duality, the extension would be a limit of networks. Restricting a network to a part `M_d` of its site algebra gives a network. So `phi` would be a limit of networks and their energies would come arbitrarily near `e(h)`.

*Finite entanglement.* If `phi` is pure, `N(K_s)` and `N(F - K_s)` commute and generate `B(H)`, so both are factors. If `N(K_s)` is of type I, then `H = H_1 (x) H_2` with `N(K_s) = B(H_1) (x) 1`, and `N(F - K_s) = 1 (x) L` with `L` generating `B(H_2)`; so `L = B(H_2)` and duality holds. Let a pure `phi` be across the cut a finite sum of products `f_i(y) g_i(x)`; a pure network is, because the pairing on one edge has finitely many terms. Take the `f_i` linearly independent and the `g_i` linearly independent, and `y_k` in `A_(F - K_s)` with `f_i(y_k) = delta_ik`. Then
`g_k(x) = phi(y_k x) = <pi(y_k)^* Omega, pi(x) Omega>` is normal for the restriction of `phi` to `A_(K_s)`. In the same way `f_k` is normal for the restriction to the other side. So `phi` is normal for the product of the two restricted representations, which generate factors (the restriction to `K_s` generates `N(K_s) q`, isomorphic to the factor `N(K_s)`, and likewise on the other side), and `B(H)` is isomorphic to the tensor product of these factors. Hence `N(K_s)` is of type I.

*Evolutions.* Let `phi` be a pure product state composed with a time evolution whose interaction terms crossing the cut have a finite sum of norms. For a finite region `L` let `V_L` be the sum of the terms in `L` that cross the cut. `V_L` converges in norm, so the Dyson series that compare the evolution of `L` with and without
`V_L` converge in norm to a unitary of `A` (their terms are integrals of products of `alpha^L_s(V_L)`, where `alpha^L` is the evolution of `L`, and `alpha^L_s -> alpha_s` pointwise in norm for all `s` up to the final time). Hence the evolution is an inner automorphism times a limit of products of automorphisms of the two sides, and this limit is again such a product, because the inverses converge too, so the limit maps each side onto itself. So `N(K_s)` is of type I.

*The example.* The sum of the norms of the terms crossing an edge is `sum over n of n 3^(n-1) 9^(-n)`, which is finite. Up to automorphisms of the two sides the vector is the function `exp(i sum 9^(-|g^(-1)h|) x_g y_h)` of `x` in `{0,1}^(K_s)` and `y` in `{0,1}^(F - K_s)`. Let `x` be `1` only at `s^k`, `k = 1,...,m`, and look at the sites
`h = s^(-l)`, `l >= 0`. The vectors `(1, exp(i 9^(-(k+l))))` for different `k` are not parallel. Tensoring over `m - 1` values of `l` makes the `m` vectors linearly independent. The function is continuous, because the sum converges uniformly, and the product measure charges every nonempty open set.
If the Schmidt rank were `r`, every determinant of size `r + 1` of values of the function would vanish almost everywhere, hence everywhere. Letting `y` vary only at the `m - 1` chosen sites and be `0` elsewhere, we get Schmidt rank at least `m`, for every `m`, while a pure network has finite Schmidt rank across every edge.
