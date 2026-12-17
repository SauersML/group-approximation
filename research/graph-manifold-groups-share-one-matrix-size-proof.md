---
rg: 2
id: graph-manifold-groups-share-one-matrix-size-proof
kind: route
title: Peripheral types that look the same from both sides of a torus, in a dimension that does not depend on the piece, and Wise's degree argument
target: graph-manifold-groups-share-one-matrix-size
requires:
  - deligne-simpson-irreducible-solutions-in-f-region
---

*16 December 2026. Written by one AI agent. Nobody else has read it yet.*

All representations are over `C` or over a purely transcendental extension of `C`. A countable group with a faithful representation of size `N` over such a field embeds in `GL_N(C)`, because the matrix entries lie in a countable field of characteristic 0, and every such field embeds in `C`.

## 0. Peripheral types

Let `P = Z^2`. For a nonzero homomorphism `h : P -> C` let `E_r(h)` be the representation `p -> exp(h(p) J_r)`, where `J_r` is one nilpotent Jordan block of size `r`. Then `E_r(ch) = E_r(h)` for `c != 0`, `E_r(h)` is self-dual, and `E_2(h) (x) E_2(h) = E_3(h) + 1` (equality means isomorphism).

`Reg` is the regular representation of `P/7P`, pulled back to `P`. It has dimension 49. It is self-dual and does not change under automorphisms of `P`, and `Reg (x) Reg = 49 Reg`.

Fix `d = 504 = 7 * 72` and `a = 72 * 49 = 3528`, so that `504^2 = 72 a = 72^2 * 49`.

## 1. Pieces

Let `G` be the fundamental group of an orientable Seifert manifold with orientable hyperbolic base orbifold `O`, of genus `g`, with cone points of orders `alpha_1, ..., alpha_r` and with `k` boundary circles. So

`G = < a_j, b_j, x_i, c_e, z | z central, x_i^(alpha_i) z^(beta_i) = 1, [a_1,b_1]...[a_g,b_g] x_1...x_r c_1...c_k = z^b >`,

with `gcd(alpha_i, beta_i) = 1`. If `r >= 1` or `k >= 1` we take `b = 0`, by changing `beta_1` or `c_1`. Only for `r = k = 0` (a circle bundle over a closed surface) `b` may be different from 0. The peripheral groups are `P_e = <c_e, z> = Z^2`. In this section the index `e` runs over the boundary circles.

**Lemma 1.** *Let `zeta^7 = 1`; if `k = 0` let `zeta = 1`. There is an irreducible representation `F_zeta` of `G` of dimension `d` with `z = zeta` in which every `x_i` is diagonalizable and every `c_e` is diagonalizable with each 7th root of unity as an eigenvalue of multiplicity 72. If `zeta = 1` there is also a representation `F''` of dimension `d - 1` with `z = 1` in which `c_e` has the same eigenvalues, with one eigenvalue 1 less.*

*Proof.* Let `D` be `d` or `d - 1`. We choose spectra.

- *For `x_i`:* fix `theta` with `theta^(alpha_i) = zeta^(-beta_i)`. The eigenvalues shall be `theta w` with `w` in the group `mu` of roots of unity of order dividing `alpha_i`, with product 1. This is possible with multiplicities at most `ceil(D/alpha_i) + 1`. First, `theta^D` lies in `mu`: for `D = d` because `7 | d`, and for `D = d - 1` because `zeta = 1`. So we need `D` elements of `mu` with a given product. Write `D = q alpha_i + s` with `0 <= s < alpha_i`. If `s > 0`, take every element `q` times and add `s` different ones; sums of `s` different residues modulo `alpha_i` take every value. If `s = 0`, take every element `q` times and, if necessary, replace one element by another.
- *For `c_e`:* as in the statement. The determinant is 1, because the product of all 7th roots of unity is 1.
- *If `g >= 1`:* add two further classes, `Y` with `D` different eigenvalues, and the class of the inverses.

The product of all determinants is 1. The long relation asks for the product `zeta^b`, and this is 1: `b = 0`, or `k = 0` and `zeta = 1`. Let `mu_s` be the largest multiplicity in the class number `s`. Then `D - mu_s` is at least `D - ceil(D/alpha_i) - 1` for `x_i`, which is at least 250 and grows with `alpha_i`; it is at least 431 for `c_e`, and `D - 1` for the two extra classes. We need that the sum is larger than `2D`. For `D = 504` the values for orders 2, 3, 4, 5, 7 are 251, 335, 377, 402, 431, and 432 for `c_e`. For `D = 503`, needed only if `k >= 1`, they are 250 and 334 for orders 2 and 3, and 431 for `c_e`.

- `g >= 1`: the two extra classes give `2D - 2`, and there is at least one more class, or `g >= 2`. In the last case, if `r = k = 0`, use two pairs of extra classes.
- `g = 0, k = 0`: every hyperbolic triple of orders dominates `(2,3,7)`, `(2,4,5)` or `(3,3,4)`. The sums are at least 1017, 1030, 1047, and `2D = 1008`. For four cone points, not all of order 2, the sum is at least `3 * 251 + 335`. For five or more it is at least `5 * 251`.
- `g = 0, k = 1`: then `r >= 2`, and if `r = 2` the orders are not `(2,2)`. The sum is at least `251 + 335 + 432 = 1018` (for `D = 503`: `250 + 334 + 431 = 1015 > 1006`). For `r >= 3` it is larger.
- `g = 0, k = 2`: then `r >= 1`, and the sum is at least `2 * 431 + 250`. For `k >= 3` it is at least `3 * 431`.

By `deligne-simpson-irreducible-solutions-in-f-region` there is an irreducible tuple with product 1 in these classes. If `g = 0`, this is the representation. If `g >= 1`, let `y_1, y_2` be the elements of the extra classes, standing first in the product. As `y_2` is conjugate to `y_1^(-1)`, there is `b` with `y_2 = b y_1^(-1) b^(-1)`, so `y_1 y_2 = [y_1, b]`. Put `a_1 = y_1, b_1 = b`, in the same way for a second pair, and `a_j = b_j = 1` for the other handles. QED

Note that `F_zeta` restricted to `P_e` is the sum of 72 copies of each character of `P_e/7P_e` with `z = zeta`. So for `k >= 1`

`(sum of the F_zeta over all 7th roots of unity) | P_e = 72 Reg`, and also `F := 1 + F'' + (sum of the F_zeta, zeta != 1)` has `F | P_e = 72 Reg`.

**Lemma 2.** *Let `t` be a complex number, and for every `e` let `h_e : P_e -> C` be a homomorphism with `h_e(z) = t`. Then `G` has a representation `W_zeta(h)` of dimension `3d` whose restriction to every `P_e` is `E_2(h_e) (x) F_zeta + F_zeta` (if `h_e = 0`, read `E_2(h_e) = 1 + 1`), and in which `z` acts on `F_zeta + F_zeta + F_zeta` by `zeta` times the matrix `U(0,0,t)` below. This includes the case `k = 0`, with `zeta = 1`.*

*Proof.* Let `A = End(F_zeta)`, with `G` acting by conjugation. The centre `z` acts trivially. For `X, Y, C` in `A` let `U(X,Y,C)` be the block matrix with rows `(1, X, C)`, `(0, 1, Y)`, `(0, 0, 1)`. Write `F(s)` also for the block diagonal matrix with three blocks `F_zeta(s)`.

Let `Q_G` be the quotient of `G` by `z` and all `c_e^7`. This is the group of a closed hyperbolic orbifold, because the orders 7 at the cusps keep the base hyperbolic (the sums in Lemma 1 show this, or: a hyperbolic orbifold with cusps stays hyperbolic if the cusps are replaced by cone points of order at least 7). `A` is a representation of `Q_G`, and `H^0(Q_G; A) = C` because `F_zeta` is irreducible. Over `C`, `Q_G` satisfies Poincaré duality in dimension 2, and `A` is self-dual by the trace form. So `H^2(Q_G; A) = C`, and

`dim H^1(Q_G; A) = 2 - chi`, with `chi = (2 - 2g) d^2 - sum over s of (d^2 - dim A^s)`,

where `s` runs over all `x_i` and `c_e`. As `dim A^s` is at most `d mu_s`, the inequality in Lemma 1 gives `chi < 0` for `g = 0`, and for `g >= 1` this is clear. So `H^1(Q_G; A) != 0`, and by duality there are cocycles `X, Y : Q_G -> A` with `tr (X cup Y) != 0` in `H^2(Q_G; C) = C`.

*Choice on the generators.* For `s = x_i` or `s = c_e`, the image of `s` in `Q_G` has finite order. So `X(s) = X_s - s X_s` and `Y(s) = Y_s - s Y_s` for some `X_s, Y_s` in `A`. For any `C_s` in `A` the element `U(X_s, Y_s, C_s) F(s) U(X_s, Y_s, C_s)^(-1)` has the form `U(X(s), Y(s), *) F(s)`. Put

- `rho(z) = zeta U(0,0,t)`,
- `rho(x_i) = U(X_s,Y_s,C_s) F(x_i) U(X_s,Y_s,C_s)^(-1) U(0,0,-beta_i t/alpha_i)`,
- `rho(c_e) = U(X_s,Y_s,C_s) F(c_e) U(X_s,Y_s,C_s)^(-1) U(0,0,h_e(c_e))`,
- `rho(a_j) = U(X(a_j), Y(a_j), *) F(a_j)`, and the same for `b_j`, with any entries `*`.

Scalar matrices in the corner are central here. So `rho(x_i)^(alpha_i) = zeta^(-beta_i) U(0,0,-beta_i t) = rho(z)^(-beta_i)`. The restriction to `P_e` is conjugate to `p -> U(0,0,h_e(p)) F(p)`, as required. Only the long relation is left. The product `[rho(a_1),rho(b_1)]...rho(c_k)` is `U(0,0,Q)` with `Q` in `A`, because `X` and `Y` are cocycles and `F_zeta` is a representation with `F_zeta(z^b) = 1`. It has to be `rho(z)^b = U(0,0,bt)`; so we need `Q = b t`.

*What can be changed.* If we change the `C_s` and the entries `*`, then `Q` changes by an arbitrary element of the sum of the subspaces `(1 - w) A`, where `w` runs over the elements `u s u^(-1)` for `s = x_i, c_e` (`u` is the part of the long relation before `s`), and `u a b a^(-1) u^(-1)` and `(ua) b a^(-1) b^(-1) (ua)^(-1)` for the handles. These elements `w` generate `G` modulo `z`. As `(1 - w w')B = (1 - w) w' B + (1 - w') B`, the sum is the span of all `(1 - w)A` with `w` in `G`. Its annihilator under the trace form is `A^G = C`. So the sum is the space of matrices of trace 0. Hence we can reach that `Q` is a scalar `q`, and `q = tr(Q)/d` does not depend on these choices.

*The scalar.* We need `q - b t = 0`. Now `d (q - b t) = d (sum of the h_e(c_e) - t sum of the beta_i/alpha_i - b t) + kappa(X,Y)`, where `kappa(X,Y)` is the trace of the corner for `t = 0, h = 0`. In this case the elements `U(X(s), Y(s), *)`, together with the images of the generators `s`, satisfy all relations of `Q_G` other than the long one in the semidirect product of the group of all `U(X,Y,C)` with `Q_G`. So `kappa(X,Y)` is the obstruction to lift `(X,Y)`, that is `tr (X cup Y)` evaluated on the fundamental class, up to a nonzero factor. So `kappa` is not 0 for our `X, Y`. Replacing `X` by `lambda X` multiplies `kappa` by `lambda` (conjugate by the block diagonal matrix `(lambda, 1, 1)`). So we can choose `lambda` with `q = b t`. QED

For `k >= 1` let `W(h)` be the sum of the `W_zeta(h)` over all 7th roots of unity. Then

`W(h) | P_e = 72 (E_2(h_e) + 1) Reg`, and

`(W(h) (x) W(h)^*) | P_e = 504^2 (E_3(h_e) + 2 E_2(h_e) + 2) Reg`   (if `h_e != 0`).

The dimension of `W(h)` is `3 * 504 * 7`.

## 2. The vertex representations

Let `M` be closed, orientable, irreducible, a graph manifold and not geometric. Cut `M` along its JSJ tori. The vertex groups are

- `G_v`, the group of a Seifert piece with hyperbolic base orbifold `O_v` (perhaps not orientable), with at least one boundary torus, or
- `K`, the group of the twisted interval bundle over the Klein bottle. It has one boundary torus, and its peripheral group `P` has index 2 in `K`.

Two pieces of the second kind are not glued to each other, because then `M` would be geometric. We use oriented edges `e` of the graph; `e` starts at `v` and ends at `w`, and `ebar` is the same edge backwards. The oriented edges that start at `v` are the boundary tori of the piece `v`. `P_e` is the edge group, seen in the group of the vertex where `e` starts.

*The two homomorphisms of an edge.* If `v` has hyperbolic base, let `eta_e : P_e -> Q` be a nonzero homomorphism that kills the fibre `z_v`. It is unique up to a factor. If `w` is of the second kind, let `theta` be the automorphism of `P` given by conjugation with an element of `K` outside `P`, and let `eta_ebar = eta_e o theta` (after the identification of the two groups). In all cases `eta_ebar(z_v) != 0`: the fibres of neighbouring pieces do not match, and in the second case `z_v` is not a multiple of an eigenvector of `theta`, because these are the fibres of the two Seifert fibrations of the piece `w`.

*The type of an edge.* Let

`T_e = 2 * 504^2 (E_3(eta_e) + E_3(eta_ebar) + 2 E_2(eta_e) + 2 E_2(eta_ebar) + 4) Reg`.

It is symmetric in `e` and `ebar`. Its dimension is `N_0 = 2 * 504^2 * 18 * 49 = 36 * 504^2 * 49`.

**Hyperbolic base.** Let `R_v : G_v -> SO(2,1)` be the holonomy of a complete hyperbolic structure of finite area on the interior of `O_v`; we use that the group of all isometries of the hyperbolic plane, also those that reverse the orientation, is isomorphic to `SO(2,1)`. The kernel of `R_v` is `<z_v>`. On `P_e`, `z_v` acts trivially and `c_e` is parabolic, so `R_v | P_e = E_3(eta_e)`.

Let `G_v^0` be the centralizer of `z_v`. It has index 1 or 2 in `G_v`, and it is the group of a piece as in Section 1, with base `O_v` or its orientable double cover. For a representation `B` of `G_v^0` let `I(B)` be the induced representation of `G_v` if the index is 2, and `B + B` if the index is 1. Choose on `G_v^0`

- `F` as after Lemma 1,
- `W' = W(eta_ebar)`, with the factors chosen such that `eta_ebar(z_v) = 1` for all `e`,
- `W'' = W(eta_e)`, with `eta_e(z_v) = 0`.

If the index is 2, every boundary circle of `O_v` has two lifts. Let `P_e` and `g^(-1) P_e g` be the two peripheral groups, `g` in `G_v` outside `G_v^0`. For the second one we take the homomorphisms `p' -> -eta_ebar(g p' g^(-1))` and `p' -> eta_e(g p' g^(-1))`. As `g z_v g^(-1) = z_v^(-1)`, the value at `z_v` is again 1, and 0. The restriction of `I(B)` to `P_e` is the sum of `B | P_e` and of `B | g^(-1) P_e g` transported to `P_e` by conjugation with `g`. A sign does not change `E_r(h)`. So both parts have the same type. Define

`V_v = R_v (x) I(F)^a + I(W' (x) W'^*) + I(W'')^(2a)`.

By Section 1, with `72 a = 504^2`, the restriction of `V_v` to every `P_e` is `T_e`:

- the first summand gives `2 * 504^2 E_3(eta_e) Reg`,
- the second gives `2 * 504^2 (E_3(eta_ebar) + 2 E_2(eta_ebar) + 2) Reg`,
- the third gives `2 * 504^2 (2 E_2(eta_e) + 2) Reg`.

`V_v` is faithful: `R_v` has kernel `<z_v>`, and a nontrivial power of `z_v` acts nontrivially on the second summand. As `F` contains the trivial representation 1, so does `I(F)`. So `V_v = (R_v (x) 1) + V_v'` with a second representation `V_v'` of `G_v`.

**Second kind.** Let `w` be of the second kind, and `e` the edge that ends at `w`. Let `V_w` be the sum of two copies of the representation of `K` that is induced from the representation `504^2 (E_3(eta_e) + 2 E_2(eta_e) + 2) Reg` of `P`. Its restriction to `P` is `T_e`, because `E_r(eta_e) o theta = E_r(eta_ebar)`. It is faithful: on `P` because `eta_e` and `eta_ebar` are not proportional, and an element outside `P` exchanges the two summands.

## 3. Vectors and covectors

*Two kinds of blocks.* Let `v` have hyperbolic base and let `e` start at `v`. Let `l_e` be a nonzero isotropic vector in `R_v` that is fixed by `P_e`, and `l_e^*` the functional `<l_e, .>` on `R_v`, extended by 0 to `V_v'`. Both are fixed by `P_e`, and `l_e^*(l_e) = 0`.

**(1)** *For `h` in `G_v` and `e, f` starting at `v`: `l_e^*(h l_f) = 0` if and only if `e = f` and `h` is in `P_e`.* Two isotropic vectors are orthogonal only if they are proportional. So `h` maps the cusp of `f` to the cusp of `e`, and the stabilizer of the cusp of `e` in `G_v` is `P_e`.

*The gluing maps.* Let `e` go from `v` to `w`. We choose an isomorphism `C_e : V_w -> V_v` of representations of the edge group, with `C_ebar = C_e^(-1)`.

- *Both bases hyperbolic.* `V_v' | P_e` contains `E_3(eta_ebar)` (from `W' (x) W'^*`), so it has a decomposition `V_v' = L_e + (rest)` as a representation of `P_e` with `L_e = E_3(eta_ebar)`. Do the same at `w`: `V_w' = L_ebar + (rest)` with `L_ebar = E_3(eta_e)`. Let `C_e` map `R_w (x) 1` to `L_e`, and `L_ebar` to `R_v (x) 1`, and the rest to the rest. By Krull and Schmidt the rests are isomorphic.
- *`w` of the second kind.* `V_w | P` contains `E_3(eta_e)`. Let `C_e` map such a summand `L_ebar` to `R_v (x) 1`, and the rest to `V_v'`. Moreover `V_w` contains the representation of `K` induced from the trivial representation of `P`, with basis `u_1, u_2`, fixed by `P` and exchanged by the elements outside `P`; it is a direct summand, and we choose `L_ebar` inside a complementary summand.

*The shear.* Let `lambda_e, mu_e, nu_e, lambda'_e, mu'_e, nu'_e` be independent variables, one set for each unoriented edge with a chosen orientation `e`.

- *Both bases hyperbolic.* Put `x_e = lambda_e l_e + mu_e C_e l_ebar` and `phi_e = lambda'_e l_e^* + mu'_e l_ebar^* o C_e^(-1)`. Put `x_ebar = C_e^(-1) x_e` and `phi_ebar = phi_e o C_e`. This is the same formula with `lambda_ebar = mu_e`, `mu_ebar = lambda_e`, and the same for the variables with a prime.
- *`w` of the second kind.* Put `y = u_1` and `y^* = u_2^*` (the second coordinate, 0 on the complementary summand), and `x_e = lambda_e l_e + nu_e C_e y`, `phi_e = lambda'_e l_e^* + nu'_e y^* o C_e^(-1)`. Again `x_ebar = C_e^(-1) x_e` and `phi_ebar = phi_e o C_e`.

`x_e` and `phi_e` are fixed by the edge group. Also `phi_e x_e = 0`: the mixed terms vanish because the blocks are different, and `l_e^*(l_e) = 0`, `y^*(y) = 0`.

**(2)** *Let `e, f` start at `v` and `h` be in the vertex group. If `phi_e h x_f = 0`, then `e = f` and `h` is in `P_e`.*

- *`v` with hyperbolic base.* `R_v (x) 1` and `V_v'` are invariant under `G_v`. So `phi_e h x_f = lambda'_e lambda_f l_e^*(h l_f)` + (a complex number) times (`mu'_e` or `nu'_e`) times (`mu_f` or `nu_f`). The two monomials are different, also if `f = ebar`, where they are `lambda'_e mu_e` and `mu'_e lambda_e`. So `l_e^*(h l_f) = 0`. Use (1).
- *`v` of the second kind.* Then `e = f`. If `h` is not in `P`, the coefficient of `nu' nu` in `phi_e h x_e` is `y^*(h u_1) = u_2^*(u_2) = 1`. So `phi_e h x_e != 0`.

## 4. The degree argument (Wise)

Let `k_0` be the field generated over `C` by the variables of Section 3, and `u` one more variable. Choose signs with `eps_ebar = -eps_e`, and put

`X_e = (1 + eps_e u x_e phi_e) C_e = C_e + eps_e u x_e phi_ebar`.

As `phi_e x_e = 0` and by the choice of `x_ebar, phi_ebar`, we have `X_ebar = X_e^(-1)`. `X_e` commutes with the action of the edge group in the same way as `C_e`. So the vertex representations and the `X_e` define a representation of `pi_1(M)`, the fundamental group of the graph of groups, on `V_v` for a base vertex `v`, over `k_0(u)`.

Let `g != 1` be in `pi_1(M)`. Write `g = h_0 e_1 h_1 e_2 ... e_n h_n` as a path with the smallest number `n` of edges. If `n = 0`, then `g` acts nontrivially because the vertex representation is faithful. Let `n > 0`. There is no `i` with `e_(i+1) = ebar_i` and `h_i` in `P_(ebar_i)`. By (2), `phi_(ebar_i) h_i x_(e_(i+1)) != 0` for `1 <= i < n`. So the coefficient of `u^n` in the matrix of `g` is

`+- h_0 x_(e_1) (phi_(ebar_1) h_1 x_(e_2)) ... (phi_(ebar_(n-1)) h_(n-1) x_(e_n)) phi_(ebar_n) h_n`,

which is not 0. So `g` acts nontrivially. The representation is faithful, of dimension `N_0`.

## 5. All other manifolds of the theorem

**Geometric manifolds.** Let `M` be closed, orientable and geometric.

- For the seven geometries other than that of the universal cover of `SL_2(R)`, the isometry group of the model space is a linear Lie group. (For `S^3`, `S^2 x R`, `R^3`, `H^3` and `H^2 x R` this is clear. For Nil it is the semidirect product of a unipotent group and `O(2)`, for Sol the semidirect product of `R^2 x| R` and a finite group.) `pi_1(M)` is a subgroup of it, except for `S^2 x R`, where `pi_1(M)` is `Z` or the infinite dihedral group. So one size is enough for all of them, and it is small.
- In the remaining geometry `M` is Seifert fibred over a closed hyperbolic orbifold `O`. Let `R` be the holonomy of `O` in `SO(2,1)`, with kernel `<z>`. Let `G^0` be the centralizer of `z`, of index at most 2. Lemma 2 with `k = 0`, `zeta = 1` and `t = 1` (here `b` may be different from 0, if there are no cone points) gives a representation of `G^0` of dimension `3 * 504` in which `z` is unipotent and not 1. The sum of `R` and the induced representation is faithful, of dimension at most `3 + 6 * 504`.

So every closed orientable irreducible 3-manifold that is not mixed, and `S^2 x S^1`, has a fundamental group in `GL_(N_0)(C)`.

**Lemma 3 (free products; known, going back to Nisnevich).** *Let `A_1, A_2, ...` be finitely or countably many countable subgroups of `GL_n(C)`, `n >= 2`. Then their free product embeds in `GL_(n+1)(C)`.*

*Proof.* Embed `GL_n` in `GL_(n+1)` by adding an entry 1. Now no `a != 1` in `A_i` is scalar. Choose one after the other vectors `x_i` and covectors `phi_i` with `phi_i x_i = 0`, with `phi_i a x_i != 0` for all `a != 1` in `A_i`, and with `phi_i x_j != 0` for `i != j`. This is possible: the pairs `(x, phi)` with `phi x = 0` form an irreducible variety, and countably many proper closed subsets are to be avoided. (If `a` is not scalar, there is `x` with `a x` not in `C x`, and then `phi` with `phi x = 0`, `phi a x != 0`.) Let `s` be a variable and `g_i = 1 + s x_i phi_i`. For `a != 1` in `A_i` the matrix `g_i a g_i^(-1)` has degree 2 in `s`, with leading coefficient `-(phi_i a x_i) x_i phi_i`. For a product of such matrices with indices `i_1, ..., i_m`, neighbours different, the coefficient of `s^(2m)` is a nonzero multiple of `(phi_(i_1) x_(i_2)) ... (phi_(i_(m-1)) x_(i_m)) x_(i_1) phi_(i_m)`, which is not 0. So the groups `g_i A_i g_i^(-1)` generate their free product. QED

**End of the proof.** Let `M` be closed and orientable without mixed prime summands. Then `pi_1(M)` is a free product of groups in `GL_(N_0)(C)`, so it embeds in `GL_(N_0 + 1)(C)`. If `M` is not orientable, induce from the orientable double cover. So `N = 2(N_0 + 1)` is enough. QED

If `M` is a compact orientable graph manifold with incompressible boundary tori, its double is a closed manifold without mixed summands, and `pi_1(M)` is a subgroup of the group of the double, because `M` is a retract of it.
