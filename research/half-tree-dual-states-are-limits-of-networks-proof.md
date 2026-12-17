---
rg: 2
id: half-tree-dual-states-are-limits-of-networks-proof
kind: route
title: Cut every edge by putting a finite piece of a half-tree on one side and its mirror image under Tomita's conjugation on the other
target: half-tree-dual-states-are-limits-of-networks
requires: []
---

Inner products are linear in the second variable. `U_g` is the unitary on `H` that implements translation by `g`; it fixes `Omega`.

## 1. Networks

Let `s` be `a` or `b`. The pairing of `B_s^op` and `B_s` is nondegenerate. So a functional `f` on `B_s` has a unique `f#` in `B_s^op` with `f(x) = <f#, x>`, and a functional `f` on `B_s^op` has a unique `f#` in `B_s`
with `f(y^op) = <y^op, f#>`. If `R` is a matrix algebra and `rho` a positive functional on `R (x) B_s^op`, write `rho(r (x) y^op) = Tr(y T(r))`; then `T : R -> B_s` is completely positive, and `r -> rho(r (x) .)# = sigma_s^(-1/2) T(r) sigma_s^(-1/2)` is
completely positive too. The same holds with `B_s` and `B_s^op` exchanged. The functional `Tr(sigma_s .)` goes to `1` in both cases.

Let `D` be a finite connected set of sites, `r` in `D`, and `x_g` in `M_d` for `g` in `D`. Working inwards to the root `r`, define for `g` in `D`, `g != r`, with parent `p` and `g = pt`, `t` in `S`, the element `Z_g = f#` of `B_t`, where `f` is the functional on `B_(t^(-1))`

`f(y) = omega(x_g (x) y (x) (product over u != t^(-1) of Z_(gu)))`, with `Z_(gu) = 1` if `gu` is not in `D`.

Let `phi_omega` of the product of the `x_g` be `omega(x_r (x) (product over u of Z_(ru)))`.

- *Positive and consistent.* For `t` in `S` let `E_t : M_d (x) (product over u != t^(-1) of B_u) -> B_t`, `r -> omega(r (x) .)#`. It is unital and completely positive. On `A_D` the functional `phi_omega` is `omega` composed with the maps `E_t`, each tensored with identities; so it is positive and unital. If `x_g = 1` and all `Z_(gu) = 1`, then `f` is the marginal and `Z_g = 1`; so larger `D` give the same value.
- *The root does not matter.* Move it from `r` to a neighbour `w = rt`. Let `f_r` be the functional on `B_t` given by everything on the side of `r`, and `f_w` the one on `B_(t^(-1))` given by everything on the side of `w`. The two values are `f_r(f_w#)` and `f_w(f_r#)`. Both are the pairing of `f_r#` and `f_w#`.

So `phi_omega` is a state, and it is translation-invariant.

## 2. The vertex states

For `s = a, b` let `N = N(K_s)`. By 2 its commutant is `N(F - K_s) = U_s N(K_(s^(-1))) U_s^*`, for which `Omega` is separating by 1. So `Omega` is cyclic and separating for `N`. Let `J_s` be the modular conjugation.
Then `J_s N(K_s) J_s = N(K_s)' = N(F - K_s)`.

For `j >= 1` let `B_s = A_X`, `X` the part of `K_s` in the ball of radius `j`, and `sigma_s` the density matrix of `phi` on it; it is faithful by 1. Define

- `i_s : B_s -> N(K_s)`, `i_s(x) = pi(x)`,
- `i_(s^(-1)) : B_s^op -> N(K_(s^(-1)))`, `i_(s^(-1))(y^op) = U_s^* J_s pi(y)^* J_s U_s`.

Both are unital *-homomorphisms. The four algebras `N(K_t)`, `t` in `S`, and `pi(M_d)` at the site `1` commute, because they belong to different sites. So

`omega_j(x (x) (product of z_t)) = < Omega, pi(x) (product over t of i_t(z_t)) Omega >`

is a state. Its marginals are right: `phi(i_s(x)) = Tr(sigma_s x)`, and `<Omega, J_s pi(y)^* J_s Omega> = <Omega, J_s pi(y)^* Omega> = <pi(y)^* Omega, Omega> = phi(y)`. So `omega_j` is a vertex state.

## 3. One edge

Let `L^2(B_s)` be `B_s` with the inner product `Tr(x^* y)`, `J_0(x) = x^*`, and `W : L^2(B_s) -> H` the isometry `W(x sigma_s^(1/2)) = pi(x) Omega`. Put `C_j = W J_0 W^*`, an antilinear contraction on `H`.

*Outward along `s`.* Let `X` be in `N(K_s)`, and `f(y^op) = <Omega, J_s pi(y)^* J_s X Omega>`. Put `E = f#` in `B_s`. The definition says `Tr(sigma^(1/2) y sigma^(1/2) E) = f(y^op)`. The left side is `<J_0(y sigma^(1/2)), E sigma^(1/2)>`. The right side is
`<J_s W(y sigma^(1/2)), X Omega> = <J_s X Omega, W(y sigma^(1/2))> = <J_0(y sigma^(1/2)), J_0 W^* J_s X Omega>`. Hence `i_s(E) Omega = C_j J_s X Omega`. (3a)

*Outward along `s^(-1)`.* Let `X` be in `N(F - K_s)`, and `f(x) = <Omega, X pi(x) Omega>` on `B_s`. Put `E^op = f#`. Then `Tr(sigma^(1/2) E sigma^(1/2) x) = <X^* Omega, W(x sigma^(1/2))>`, so `J_0(E sigma^(1/2)) = W^* X^* Omega`. The map `X -> E` commutes with `*`, so
`E^* sigma^(1/2) = J_0 W^* X Omega`. Hence `i_(s^(-1))(E^op) Omega = U_s^* J_s pi(E^*) Omega = U_s^* J_s C_j X Omega`. (3b)

**Lemma.** `C_j -> J_s` strongly as `j` grows.

*Proof.* Let `S_0` be the closure of `x Omega -> x^* Omega`, `x` in `N(K_s)`, with polar decomposition `J_s Delta^(1/2)`. On `H_j = W L^2(B_s)` let `S_j` be its restriction to `pi(B_s) Omega`; it is closed, because `H_j` has finite dimension, and its polar decomposition is `C_j Delta_j^(1/2)`,
where `Delta_j^(1/2)` is `v -> sigma_s^(1/2) v sigma_s^(-1/2)` carried over by `W`. The graphs of the `S_j` increase with `j`. By Kaplansky's density theorem in the strong* form their union is dense in the graph of `S_0`. So the real-linear orthogonal projections onto the graphs in `H + H` converge strongly.
The projection for `S_j` sends `(xi, 0)` to `(R_j xi, C_j G_j xi)`, also when `xi` is not in `H_j`. With `Q_j` the projection onto `H_j`, this gives strong convergence of
`R_j = (1 + Delta_j)^(-1) Q_j` to `R = (1 + Delta)^(-1)`, and of `C_j G_j` to `J_s G`, where `G_j = (R_j - R_j^2)^(1/2)` and `G = (R - R^2)^(1/2) = Delta^(1/2) (1 + Delta)^(-1)`. Also `G_j -> G` strongly, by continuous functional calculus for the uniformly bounded self-adjoint `R_j`. So
`C_j G xi = C_j G_j xi + C_j (G - G_j) xi -> J_s G xi`. The range of `G` is dense and `|C_j| <= 1`. QED

## 4. The whole tree

Let `D` be finite, connected, with root `1`, and `x_g` in `M_d`. For `g` in `D` let `Z_g^j` be the elements of section 1 for `omega_j`, and let `Y_g^j` be the operator `i_t(Z_g^j)` moved to its place: `Y_g^j = U_p i_t(Z_g^j) U_p^*` for `g = pt`, `p` the parent. It lies in `N(p K_t)`, the
algebra of the half-tree beyond `g`. Let `X_g^j = pi(x_g at g) (product over the children c of g of Y_c^j)`, also in `N(p K_t)` for `g != 1`; `X_1^j` is only in `pi(A)''`. We claim

`Y_g^j Omega = T_j X_g^j Omega`, where the linear contractions `T_j` (depending on the edge) converge strongly to `1`,

and check the two cases with `X' = U_g^* X_g^j U_g`.

- `t = s`. The functional of section 1 is `f(y^op) = <Omega, i_(s^(-1))(y^op) X' Omega> = <Omega, J_s pi(y)^* J_s (U_s X' U_s^*) Omega>`, and `X = U_s X' U_s^* = U_p^* X_g^j U_p` is in `N(K_s)`, because `s(F - K_(s^(-1))) = K_s`. By (3a), `T_j = U_p C_j J_s U_p^*`.
- `t = s^(-1)`. Here `f(x) = <Omega, X' pi(x) Omega>`, and `X = X'` is in `N(F - K_s)`, because `g^(-1) p K_(s^(-1)) = s K_(s^(-1))`. As `U_p U_s^* = U_g`, (3b) gives `T_j = U_g J_s C_j U_g^*`.

By the lemma `C_j J_s -> 1` and `J_s C_j -> 1`. The maps `E_t` of section 1 are contractions, so `|Z_g^j|` is at most the product of the norms of the `x_c` beyond `g`. So all `Y_g^j` and `X_g^j` are bounded independently of `j`.

*Claim:* `X_g^j Omega -> pi(product of x_c over c in D beyond or equal to g) Omega`. Induct from the leaves. If it holds for the children `c` of `g`, then `Y_c^j Omega` has the same limit as `X_c^j Omega`, because `|T_j X_c^j Omega - P_c Omega| <= |X_c^j Omega - P_c Omega| + |T_j P_c Omega - P_c Omega|` with `P_c = pi(product)`. The operators `Y_c^j` for different children, and their limits `P_c = pi(product)`, belong to
different half-trees, so all of them commute with each other. Hence for two children
`Y_1 Y_2 Omega - P_1 P_2 Omega = Y_1 (Y_2 - P_2) Omega + P_2 (Y_1 - P_1) Omega -> 0`, and similarly for three or four. Multiplying by `pi(x_g at g)` gives the claim for `g`.

At the root, `phi_(omega_j)(product of the x_g) = <Omega, X_1^j Omega> -> phi(product of the x_g)`. Products span the local algebra, so `phi_(omega_j) -> phi` in the weak* topology.

## 5. The consequence

The larger site algebra is `M_d (x) M_k` with finite `k`. If a state `phi` of energy `e(h)` had an extension with 1 and 2, the extension would be a limit of networks. Restricting a network to a part `M_d` of its site algebra gives a network. So `phi` would be a limit of networks and their energies would come arbitrarily near `e(h)`.
