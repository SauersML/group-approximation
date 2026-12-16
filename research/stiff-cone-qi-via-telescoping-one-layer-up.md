---
rg: 2
id: stiff-cone-qi-via-telescoping-one-layer-up
kind: route
title: Test the layer above; there the map is stiff, so the bending of a layer is a sum of differences of averages of one bounded function, and the sum telescopes; make the layer exact and climb
target: stiff-cone-qi-are-affine-modulo-second-centre
requires:
  - rigid-cone-nilpotent-groups-qi-iff-isomorphic
  - qi-kept-subgroups-contain-second-centre
---
We use the notation and the results of the route `rigid-cone-qi-via-test-identity-and-singular-integral`, called [R] here: the free nilpotent group `F` with generators `X_1,...,X_r`, dilations `d_t` and the map `Pi : F -> G`; the smoothing of `f`; the compact space `O` (the closure of the translates `f_z(g) = f(z)^-1 f(zg)`) with the action `(og)(h) = o(g)^-1 o(gh)`; the derivatives `Gamma_j(o)`; the test function `eta` and the averages `v^m`. `N` is a number that is large enough for all the finitely many uses of Lemma 1 below, and `eta` is chosen for this `N`. (If Lemma 1 holds for `N`, it holds for `N+1`: apply one more derivative from the left.) `h`, `h_i` are the Lie algebras of `H`, `H_i`.

By [R], Section 4, there is a graded automorphism of `c` that describes `f` in the first layer; as there, we change the identification of the graded algebra of `h` with `c` by it, so that it becomes the identity. For `j = 1` there is nothing to prove in part 1 of Theorem 1. So let `s >= 3` and `j >= 2`.

## 1. The algebra, from any layer upwards

**Lemma 1.** Let `1 <= q <= s-1`, and suppose that no `v`, not 0, in the complexification of `V_q` has `ad v` of rank at most 1. Then there are `N` and elements `a^I_(i,j)` of `U(ff) ⊗ Hom(V_i,V_q)`, homogeneous of degree `N+i-q-1`, such that for all distributions `w_i` on `F` with values in `V_i`, `q <= i <= s`, and every word `X^I` of length `N`

`X^I w_q = sum over q < i <= s and j of a^I_(i,j) R_(i,j)`, `R_(i,j) = X_j w_i - [w_(i-1),x_j]`.

*Proof.* For `q = 1` this is Lemma 1 in [R], and the proof is the same: the module now has the generators `V_q* + ... + V_s*`. In step (a) one gets a linear function `xi`, not 0, on the complexified `V_1`, and `(w_q,...,w_s)`, not 0, with `xi(x)w_i = [w_(i-1),x]` for `i > q`. If `w_q = 0`, then all `w_i` are 0. So `w_q` is not 0, and the computation there shows `[w_q,x] = xi(x)w_(q+1)` and `[w_q,V_i] = 0` for `i >= 2`. So `ad w_q` has rank at most 1, a contradiction. Step (b) does not depend on `q`. QED

A *test function* is a smooth function `psi` on `F` with compact support that is orthogonal to all polynomials of degree less than `N`. By Lemma 2 in [R] it is a sum of `(X^I)* psi_I` with `|I| = N`. If `psi` is a test function, so is `X_j psi`.

**Consequence.** Let `l >= 1`, and suppose `|R_(i,j)| <= B l^(i-q-1)` on the ball of radius `k_0 l` for all `i > q` and `j`. Then

(1) |integral of `w_q(d_l p) psi(p) dp`| `<= C(psi) B`.

Indeed `w^_i(p) = l^(q-i) w_i(d_l p)` satisfies `X_j w^_i - [w^_(i-1),x_j] = l^(q+1-i) R_(i,j)(d_l p)`, which is at most `B`. Apply Lemma 1 to the `w^_i` and move all derivatives to the test function.

## 2. The first layer is exact up to a bounded error

By [R], after (7): `v_o(p) = o(Pi p)_1 - p_1` satisfies `v_o(p) = Y_m(oPi(p)) - Y_m(o) + O(|p| m^(-3/4))`, and `D_i = Y_(2^(i+1)) - Y_(2^i)` is given by

(2) `D_i(o) = integral of v_o(d_(2^i) p) psi(p) dp`, `psi(p) = eta(p) - 2^-Q eta(d_(1/2) p)`; `psi` is a test function.

**Proposition 1.** Assume (A) and `(B_2)`, `s >= 3`. Then the functions `Y_(2^i)` are bounded uniformly in `i`, and `|o(g)_1 - g_1| <= K` for all `o` in `O` and `g` in `G`.

*Proof.* Let `w_1 = v_o, w_2, ..., w_s` be the functions in Lemma 4 of [R], for `L = 1`, `l = 2^i` and `S = C_0 l^(1/4)`. The condition `S <= l` fails only for finitely many `i`; for these (3) and (4) are trivial, since all functions in them are bounded for bounded `l`. It says `|R_(k,j)| <= C_0 l^(k-3) S^2` for `k >= 3`. So (1) holds with `q = 2` and `B = C_0 S^2`. Apply it to the test function `X_j psi`: since the derivative of `w_2(d_l p)` is `l (X_j w_2)(d_l p)`,

(3) |integral of `(X_j w_2)(d_l p) psi(p) dp`| `= (1/l)` |integral of `w_2(d_l p) (X_j psi)(p) dp`| `<= C_0 S^2/l <= C_0 l^(-1/2)`.

Lemma 4 also says `X_j w_2 = [w_1,x_j] + (1/2)[w_1,X_j w_1] + Gamma_(j,2)`. The part of the proof of Proposition 2 in [R] that treats the quadratic term uses of the test function only that it is smooth with compact support. So it shows that in an integral against `psi` the term `(1/2)[w_1,X_j w_1] + Gamma_(j,2)` can be replaced by `u_j(oPi(d_l p))`, with a bounded continuous function `u_j` on `O` that does not depend on `i`, with an error `O(l^(-1/2))`. So (2) and (3) give

(4) `[D_i(o),x_j] = - integral of u_j(oPi(d_(2^i) p)) psi(p) dp + O(2^(-i/2))`.

Let `u_j^[m](o)` be the integral of `u_j(oPi(d_m p)) eta(p) dp`. It is bounded by a constant that does not depend on `m`. By the form of `psi` the integral in (4) is `u_j^[2^i](o) - u_j^[2^(i+1)](o)`. So the sum over `i` telescopes:

(5) `[Y_(2^i) - Y_1, x_j] = u_j^[2^i] - u_j^[1] + O(1)`, uniformly in `i` and `o`.

So `[Y_(2^i),x_j]` is bounded for every `j`. A `v` in `V_1` that commutes with all `x_j` is central, so it is 0 by `(B_1)`. So `Y_(2^i)` is bounded. Now let `m` tend to infinity in the formula before (2). QED

## 3. Climbing

We say that `f` is *exact up to layer* `k` if there is an isomorphism `phi_k : G/G_(k+1) -> H/H_(k+1)` with `f(zg) = f(z) phi_k(g)` modulo `H_(k+1)` for all `z, g`. Then `o(g) = phi_k(g)` modulo `H_(k+1)` for all `o` in `O`.

*Start.* By Proposition 1 the function `b(z) = f(z)_1 - f(1)_1 - z_1` is bounded, and so are its derivatives. Replace `f(z)` by `f(z) exp(-b(z))`, with `V_1` as a subspace of `h`. The new map is at bounded distance from the old one, smooth, with all left-invariant derivatives of its `Gamma_j` bounded, and exact up to layer 1. Here `phi_1` is the identity of `V_1`, by our choice of the identification. All later `phi_k` induce it, and we assume this in Proposition 2.

**Proposition 2.** Let `f` be exact up to layer `k`, `1 <= k <= s-2`. Then there is an isomorphism `phi_(k+1) : G/G_(k+2) -> H/H_(k+2)` that induces `phi_k`, and a function `y : O x G -> V_(k+1)` with

(6) `o(g) = phi_(k+1)(g) exp(y(o,g))` modulo `H_(k+2)`, `y(o,gh) = y(o,g) + y(og,h)`.

If `(B_(k+1))` holds, then `|y(o,g)| <= K log(2+|g|)`. If `(B_(k+2))` holds and `k <= s-3`, then `y` is bounded.

*Proof. The homomorphism.* Let `e : G -> H/H_(k+2)` be a smooth map with `e(1) = 1` that lifts `phi_k`. `H_(k+1)/H_(k+2) = V_(k+1)` is central in `H/H_(k+2)`. So `o(g) = e(g) exp(n(o,g))` modulo `H_(k+2)`, and `e(g)e(h) = e(gh) exp(-t(g,h))` with `t(g,h)` in `V_(k+1)`. From `o(gh) = o(g) (og)(h)` we get `n(o,gh) = n(o,g) + n(og,h) - t(g,h)`. Let `mu` be a `G`-invariant probability measure on `O` (`G` is amenable) and `n(g)` the integral of `n(o,g)`. Then `n(gh) = n(g) + n(h) - t(g,h)`, so `g -> e(g) exp(n(g))` is a continuous homomorphism. It is trivial on `G_(k+2)`, and it is onto, because it is so modulo commutators. As `G/G_(k+2)` and `H/H_(k+2)` have the same dimension (that of the cone), it induces an isomorphism `phi_(k+1)`. Put `y(o,g) = n(o,g) - n(g)`. Then (6) holds, and the integral of `y(o,g)` over `O` is 0 for every `g`.

*The frame.* Let `a_j` in `h` be a lift of the image of `x_j` under the derivative of `phi_(k+1)`; its component in `V_1` is `x_j`. Let `A : F -> H` be the homomorphism with `X_j -> a_j`. Then `o(Pi p) = A(p) W(p)` with `W(p)` in `H_(k+1)`. Write `W = exp(w_s) ... exp(w_(k+1))` with `w_i` in `V_i`. So `w_(k+1)(p) = y(o,Pi p)`. The derivative is `W^-1 X_j W = Gamma_j(oPi(p)) - Ad(W^-1) a_j`. In the layers `k+1` and `k+2` this says

(7) `X_j w_(k+1) = Gamma_(j,k+1) - a_(j,k+1)`, which is bounded;

(8) `X_j w_(k+2) = [w_(k+1),x_j] + u_j(oPi(p))`, `u_j = Gamma_(j,k+2) - a_(j,k+2)`, a bounded continuous function on `O`.

(`Ad(W^-1)a_j = a_j - [w_(k+1),x_j]` modulo `h_(k+3)`; and `[w_(k+1),X_j w_(k+1)]` lies in `h_(2k+2)`, with `2k+2 > k+2`.)

*The higher layers.* Let `l >= 1` and `1 <= S`, `S <= C l`, and suppose `|w_(k+1)| <= S` for `|p| <= k_0 l`; by (7) this is true for `S = C l`. We claim for `|p| <= k_0 l`

(9) `|R_(i,j)| <= C l^(i-k-3) S` for `i >= k+3`, and `|w_i| <= C l^(i-k-1) S` for `i >= k+1`.

By induction on `i`; for `i = k+2` use (8) and integrate along horizontal curves from 1. Let `i >= k+3`. The layer `i` of `W^-1 X_j W + Ad(W^-1) a_j - Gamma_j = 0` is `R_(i,j)` plus the following terms.
 - `Gamma_(j,i)` and `a_(j,i)`: bounded.
 - Brackets of one `w_b` with `a_j`, other than `[w_(i-1),x_j]`: here `b <= i-2`, so at most `C l^(i-k-3) S`.
 - Brackets of `m >= 2` of the `w_b` with `a_j`: the sum of the indices `b` is at most `i-1`, so at most `C l^(i-1-m(k+1)) S^m`. As `S <= C l` and `k >= 1`, this is at most `C l^(i-1-m(k+1)+m-1) S = C l^(i-2-mk) S <= C l^(i-k-3) S`, since `mk >= 2k >= k+1`.
 - Brackets of `X_j w_b` with `m >= 1` of the `w`: if `b >= k+2`, then `|X_j w_b| <= C l^(b-k-2) S`, and the product is at most `C l^(i-k-2-m(k+1)) S^(m+1) <= C l^(i-k-2-mk) S <= C l^(i-k-3) S`. If `b = k+1`, then `X_j w_b` is bounded, and the product is at most `C l^(i-(k+1)-m(k+1)) S^m <= C l^(i-k-2-mk) S`, the same.

This proves the first part of (9) for `i`; then `|X_j w_i| <= C l^(i-k-2) S`, and integration gives the second part.

*Averages.* As in [R] put `Y_m(o) = - integral of y(o,Pi h) eta_m(h) dh` and `D_i = Y_(2^(i+1)) - Y_(2^i)`. With `v_o(p) = y(o,Pi p)` we have `v_o = v_o^m + Y_m(oPi(.))`, and (2) holds for this `v_o`.

*The logarithm.* Assume `(B_(k+1))`. By (8), and by (9) with `S = C l`, we have `|R_(k+2,j)| <= C` and `|R_(i,j)| <= C l^(i-k-2)` for `i >= k+3`. So (1) with `q = k+1` and `B = C` says: for every test function `psi`

(10) |integral of `v_o(d_l p) psi(p) dp`| `<= C(psi)` for all `l >= 1` and `o` in `O`.

So `D_i` is bounded, uniformly in `i`. The derivatives `X_j` of `v_o^(2^i) - v_o^(2^(i+1))` are `2^-i` times integrals as in (10), for `v_(oPi(p))` and with test functions that are derivatives of `psi` by right-invariant fields. So `X_j v_o^m(p)` converges for `m = 2^i -> infinity`, uniformly in `o` and `p`, with an error at most `C/m`. The limit is a function `lambda_j(oPi(p))` with a continuous function `lambda_j` on `O`. The second derivatives `X_i X_j v_o^m(p)` are, as in (2) of [R], `m^-2` times the integral of `v_(oPi(p))(d_m q)` against a fixed smooth function of `q` with compact support and integral 0. By (7), `|v_(oPi(p))(d_m q)| <= C m` there. So they are at most `C/m`. So `lambda_j` is constant on every orbit of `G` in `O`. The orbit of `f_1` is dense, so `lambda_j` is constant. Its integral over `mu` is the limit of the integrals of `X_j v_o^m(1)`, and these are 0, because the integral of `y(o,g)` over `o` is 0 for every `g`. So `lambda_j = 0` and

(11) `|X_j v_o^m| <= C/m` for all powers `m` of 2.

Now `v_o(p) = Y_m(oPi(p)) - Y_m(o) + v_o^m(p) - v_o^m(1)`. For `m` the least power of 2 with `m >= 1+|p|` this gives `|v_o(p)| <= C log(2+|p|)`.

*Boundedness.* Let `k <= s-3` and assume `(B_(k+2))`. Now we may take `S = C log(2+l)` in (9). So (1) holds with `q = k+2` and `B = C S`. Apply it to `X_j psi`, with `psi` as in (2) and `l = 2^i`. As in (3) this gives

(12) |integral of `(X_j w_(k+2))(d_l p) psi(p) dp`| `<= C S/l`,

and by (8)

(13) `[D_i(o),x_j] = - integral of u_j(oPi(d_l p)) psi(p) dp + O(S/l) = - ( u_j^[2^i](o) - u_j^[2^(i+1)](o) ) + O(2^-i (1+i))`.

The sum over `i` telescopes, as in (5). So `[Y_(2^i),x_j]` is bounded, uniformly in `i` and `o`, for every `j`. A `v` in `V_(k+1)` that commutes with `V_1` is central, hence 0 by `(B_(k+1))`. So `Y_(2^i)` is bounded uniformly in `i`. By (11), for `m -> infinity`, `|v_o(p)| <= 2 sup |Y_m|`. QED

*The next step.* If `y` is bounded, let `y_1(z) = y(f_1,z)`, so that `f(z) = f(1) phi_(k+1)(z) exp(y_1(z))` modulo `H_(k+2)`, and replace `f(z)` by `f(z) exp(-y_1(z))`. The new map is at bounded distance from the old one, all left-invariant derivatives of its `Gamma_j` are bounded, since by (7) the derivatives of `y_1` are those of the components `Gamma_(j,k+1) - a_(j,k+1)`, and it is exact up to layer `k+1`.

## 4. Theorem 1

*Part 1.* Proposition 1 needs `(B_2)` and makes `f` exact up to layer 1. The step from `k` to `k+1` needs `(B_(k+2))` and `k+2 <= s-1`. So `(B_j)` gives a map at bounded distance from `f` that is exact up to layer `j-1`. This is part 1.

*Part 2.* Let `f` be exact up to layer `j-1`, with `phi : G/G_j -> H/H_j`, and `2j >= s+1`. Then `U = H_j` is abelian, a vector space. Let `e : G -> H` be a smooth lift of `phi` with `e(1) = 1`, and `o(g) = e(g) n(o,g)`, `n(o,g)` in `U`. Let `e(g)e(h) = e(gh) t(g,h)`, `t` in `U`. From `o(gh) = o(g)(og)(h)` we get, written additively in `U`, `n(o,gh) = t(g,h) + Ad(e(h)^-1) n(o,g) + n(og,h)`. This is linear in `n`. So the average `n(g)` over an invariant measure satisfies the same equation, and `g -> e(g)n(g)` is a continuous homomorphism `G -> H` that induces `phi`. It is onto, as it is so modulo commutators, and the dimensions agree. So it is an isomorphism. QED

## 5. Theorem 2

*The second centre.* Let `C` be stiff in every layer. If `v` in `V_i`, `i <= s-1`, is central, then `v = 0`, by `(B_(s-1))`. So the centre of `c` is `V_s`. If `v` in `V_i`, `i <= s-2`, lies in the second centre, then `[v,V_1]` is central and in `V_(i+1)`, so it is 0, and `v` is central and 0. So the second centre of `c` is `V_(s-1) + V_s`. The graded algebra of the centre of `h` lies in the centre of `c`, and that of the second centre in the second centre of `c`. On the other hand `H_s` is central and `H_(s-1)` lies in the second centre. So `Z(H) = H_s` and `Z_2(H) = H_(s-1)`.

*Parts 1 and 2.* Theorem 1 with `j = s-1`; `2(s-1) >= s+1` since `s >= 3`. So there is an isomorphism `phi : G -> H` such that `f` is at bounded distance from a map `f'` with `f'(z) = f'(1) phi(z) k(z)`, `k(z)` in `H_(s-1)`. For the logarithm use Proposition 2 with `k = s-2`: there `phi_(s-1)` is an isomorphism `G/G_s -> H/H_s`, and `f'(zg) = f'(z) phi_(s-1)(g) exp(y(f'_z,g))` modulo `H_s` with `|y| <= K log(2+|g|)`. If the averages in Proposition 2 and in part 2 of Theorem 1 are taken for the same `mu` and the same `e`, then `phi` induces `phi_(s-1)`, since the average commutes with the projection `H_(s-1) -> H_(s-1)/H_s`. Then `k(zg) = k(z) + y(f'_z,g)` modulo `H_s`, because `H_(s-1)/H_s` is central in `H/H_s`.

*Part 3.* If all quasi-isometries keep the cosets of `M`, so do the automorphisms, and `M` contains `Z_2(G)` by `qi-kept-subgroups-contain-second-centre`. Now let `M` contain `Z_2(G)`, and suppose that all automorphisms keep its cosets. Let `f` be a quasi-isometry of `G`. By part 2 it is at bounded distance from `f'(z) = h phi(z) k(z)` with `k(z)` in `Z_2(G)`. This is a subgroup of `phi(M)`, because `phi(Z_2(G)) = Z_2(G)`. So `f'` maps `gM` into `h phi(g) phi(M) = h phi(gM)`, and this set is at distance at most `T` from a coset of `M`. It remains to see that every point of `h phi(gM)` is at bounded distance from `f'(gM)`. A quasi-inverse of `f'` is at bounded distance from `z -> phi^-1(h^-1 z) k'(z)` with `k'(z)` in `Z_2(G)`, since `f'` induces `z -> h phi(z)` modulo the characteristic subgroup `Z_2(G)`, and points of `G` whose images in `G/Z_2(G)` are at distance at most `T` differ by an element of length at most `T` and an element of `Z_2(G)`. So it maps `h phi(gM)` into a bounded neighbourhood of `gM`. Apply `f'`. QED

*Nothing smaller.* Let `M` be a closed connected subgroup of `Z_2(H)`, and suppose that part 2 holds for `G = H` with `M` instead of `Z_2(H)`. We show `M = Z_2(H)`. As `2(s-1) > s`, `Z_2(H) = H_(s-1)` is abelian; we regard it as a vector space and `M` as a subspace. Let `v` be in the Lie algebra of `Z_2(H)`, `F(z) = exp(log(2+|z|)v)z` and `a(t) = log(2+|exp(tv)|)`. By Section 1 of the route of `qi-kept-subgroups-contain-second-centre`, `F` is a quasi-isometry. So `F(z) = h phi(z) k(z) c(z)` with `k(z)` in `M` and `c(z)` bounded. Let first `v` be in the Lie algebra of `Z(H)`. For `z = exp(tv)` all of `F(z)`, `phi(z)` and `h k(z) h^-1` lie in `Z_2(H)`, so `h c(z)` does, too, and it is bounded. Hence `a(t)v + t(v - phi(v))` is bounded modulo the subspace `h M h^-1`. As `a(t) -> infinity` and `a(t) = O(log t)`, first `v - phi(v)` and then `v` lies in `h M h^-1`. As `v` is central, it lies in `M`. So `M` contains `Z(H)`. Now let `v` be in the Lie algebra of `Z_2(H)` and use the same argument in `H/Z(H)`, where the image of `Z_2(H)` is central. It gives `v` in `M`.

For the logarithm let `v` be in the Lie algebra of `Z_2(H)` and not in that of `Z(H)`, and `F(z) = exp(log(2+|z|)v)z`. By the same claim (Section 1 of its route) this is a quasi-isometry. Suppose that it is at bounded distance from `h phi(z)k(z)` as in part 2, but with `|k(zg) - k(z)| = o(log |g|)` modulo the centre. Put `z = exp(tv)`. In `Z_2(H)/Z(H)`, which is a vector space and central in `H/Z(H)`, this gives `log(2+|exp(tv)|) v + tv = t phi(v) + o(log t)`, up to a bounded error; here `h` is in `Z_2(H)` modulo a bounded set, which does not matter. So `t (phi(v) - v)` is `log(2+|exp(tv)|) v + o(log t)`. The left side is linear in `t`, and the right side grows like a logarithm. This is a contradiction. QED

## 6. The examples

*Dimension 13.* Let `L` be the free Lie algebra on `V_1 = <u,v>`, with layers `L_i` of dimensions 2, 1, 2, 3, 6 for `i = 1,...,5`. As representations of `GL(V_1)`, up to powers of the determinant, `L_3 = V_1`, `L_4 = S^2 V_1`, and the bracket `V_1 ⊗ L_3 -> L_4` is the symmetric product. The bracket `V_1 ⊗ L_4 -> L_5` is onto and both sides have dimension 6, so it is an isomorphism `L_5 = V_1 ⊗ S^2 V_1`. Here `(ad u)^2 [u,v]` is `u^2` and `(ad v)^2 [u,v]` is `v^2`, so the relation is `P = u ⊗ u^2 + v ⊗ v^2`, the image of the cubic form `u^3 + v^3` in `V_1 ⊗ S^2 V_1`.

- `(B_4)`: let `w`, not 0, be complex in `V_i`. For `i = 1`: `[w,V_1]` and `[w,V_2]` are not 0 and lie in different layers. For `i = 2`: `[w,V_1] = V_3` has dimension 2. For `i = 3`: `x -> w x` is injective from `V_1` to `S^2 V_1`. For `i = 4`: `[w,V_1]` is the image of `V_1 ⊗ w`, which has dimension 2 and does not contain `P`, because `P` is not a pure tensor. So the rank is at least 2 in all cases.
- (A): the graded automorphisms are the elements of `GL(V_1)` that map the line of `P` to itself. They map the line of the cubic form `u^3 + v^3` to itself, which has three different zeros in the complex projective line. So modulo scalars they form a finite group. Hence there is an inner product on `V_1` for which all of them are conformal, and (A) holds by the third example in `rigid-cone-nilpotent-groups-qi-iff-isomorphic` (Capogna and Cowling; Cowling and Ottazzi).

*Unipotent matrices, `(B_(n-3))` for `n >= 5`.* `V_k` is spanned by the `E_(i,i+k)`. Let `v` be the sum of `a_i E_(i,i+k)`, `1 <= i <= n-k`, not 0, `k <= n-3`. We have `[v,E_(m,m+1)] = a_(m-k) E_(m-k,m+1) - a_(m+1) E_(m,m+1+k)`. If some `a_i` with `1 < i < n-k` is not 0, then `[v,E_(i+k,i+k+1)]` and `[v,E_(i-1,i)]` contain `a_i E_(i,i+k+1)` and `-a_i E_(i-1,i+k)`; the first lies in rows `i` and `i+k`, the second in rows `i-1` and `i-1-k`. So they are independent. Otherwise `a_1` or `a_(n-k)` is not 0; by symmetry let it be `a_1`. As `k+3 <= n`, `[v,E_(k+1,k+2)]` and `[v,E_(k+1,k+3)]` contain `a_1 E_(1,k+2)` and `a_1 E_(1,k+3)`. They are not 0 and lie in different layers. So `ad v` has rank at least 2. For `k = n-2` the element `E_(1,n-1)` has `ad` of rank 1.

*The corollary.* For `n >= 6`, `s = n-1 >= 5`, and Theorem 1 with `j = s-2` applies, since `2(s-2) >= s+1`. For `n = 4, 5` the class is at most 4, and part 3 of `rigid-cone-nilpotent-groups-qi-iff-isomorphic` applies. A finitely generated torsion-free nilpotent group is a lattice in its Malcev completion and quasi-isometric to it.
