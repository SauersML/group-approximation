---
rg: 2
id: nilpotent-cocycle-lifts-by-averaging-twice
kind: route
title: Make the first layer exact by a change of gauge; the mean of the linear part lifts the homomorphism once, and the quadratic part is a cup product of a cocycle that is a limit of coboundaries, so it lifts again
target: nilpotent-cocycle-linear-first-layer-lifts
requires: []
---
Notation as in the target. `n` and `n_2` are the Lie algebras of `N` and `N_2 = [N,N]`. By assumption `[N,N_2] = 1`. All integrals are over `O` with respect to `mu`. We write `y^h = h^-1 y h`.

## 1. The first layer becomes exact

Choose a linear map `V_1 -> h` that is a section of `h -> V_1`, and write `exp(v)` in `H` for `v` in `V_1`. Put `c'(o,g) = exp(x(o)) c(o,g) exp(-x(og))`. This is a cocycle, `c'(o,g)_1 = L(g)`, and `g -> log c'(.,g)` is continuous into every `L^p`, because its coordinates are polynomials in those of `c(o,g)`, `x(o)`, `x(og)`, and `G` acts continuously on `L^p(mu)`. Let `s(g) = exp(L(g))`. Then `c'(o,g) = s(g) n(o,g)` with `n(o,g)` in `N`, and `s(g)s(h) = s(gh) k(g,h)` with a polynomial map `k : G x G -> N`. In additive formulas we write `k` for `log k`. The cocycle identity becomes

(1) `n(o,gh) = k(g,h) n(o,g)^(s(h)) n(og,h)`.

## 2. The first average

`U = n/n_2` is a vector space. `H` acts on it by `Ad`, and `N` acts trivially. So `G` acts on `U` through `L`; call this action `r`. It is unipotent. Modulo `N_2`, (1) says for the class `n'` of `log n` in `U`

`n'(o,gh) = k'(g,h) + r(h)^-1 n'(o,g) + n'(og,h)`.

Let `m(g)` be the integral of `n'(o,g)`. Since `mu` is invariant, `m(gh) = k'(g,h) + r(h)^-1 m(g) + m(h)`. This is exactly the condition that `g -> s(g) exp(m(g))` is a homomorphism `phi_1 : G -> H/N_2`. It is continuous.

## 3. The second layer

Choose a linear section `U -> n`, `u -> ~u`, and put `s_1(g) = s(g) exp(~m(g))`, so `s_1(g)s_1(h) = s_1(gh) k_1(g,h)` with `k_1` in `N_2`. Write `c'(o,g) = s_1(g) exp(~a(o,g) + b(o,g))` with `a` in `U` and `b` in `n_2`. By the choice of `m`,

(2) `a(o,gh) = r(h)^-1 a(o,g) + a(og,h)`, and the integral of `a(.,g)` is 0 for every `g`.

As `N` has class at most 2, `exp(y)exp(z) = exp(y + z + [y,z]/2)` in `N`, the bracket defines a bilinear map `U x U -> n_2`, `N` acts trivially on `n_2`, and `n_2` is abelian. Let `r_2` be the action of `G` on `n_2`. There are linear maps `t_h : U -> n_2` with `Ad(s_1(h))^-1 ~u = ~(r(h)^-1 u) + t_h(u)`. So

`b(o,gh) = k_1(g,h) + r_2(h)^-1 b(o,g) + t_h(a(o,g)) + b(og,h) + [r(h)^-1 a(o,g), a(og,h)]/2`.

Let `B(g)` be the integral of `b(o,g)`. The term with `t_h` has integral 0. So

(3) `B(gh) = k_1(g,h) + r_2(h)^-1 B(g) + B(h) + q(g,h)/2`, where `q(g,h)` is the integral of `[r(h)^-1 a(o,g), a(og,h)]`.

**Lemma 1.** There is a continuous `p : G -> n_2` with `q(g,h) = p(gh) - r_2(h)^-1 p(g) - p(h)`.

Given the lemma, `B' = B - p/2` satisfies `B'(gh) = k_1(g,h) + r_2(h)^-1 B'(g) + B'(h)`, so `phi(g) = s_1(g) exp(B'(g))` is a continuous homomorphism `G -> H` with `phi(g)_1 = L(g)`. This is the theorem. If `L` is onto, then `phi(G)N = H`, so `phi` is onto, because `H` is nilpotent; and if the dimensions agree, the kernel is discrete, normal, hence central, and `H` is simply connected, so `phi` is an isomorphism.

## 4. The quadratic term

**Lemma 2.** There are `z_i` in `L^2(O,mu;U)` such that `a_i(o,g) = z_i(og) - r(g)^-1 z_i(o)` converges to `a(o,g)` in `L^2(mu)`, uniformly for `g` in compact sets.

*Lemma 2 implies Lemma 1.* Let `q_i(g,h)` be the integral of `[r(h)^-1 a_i(o,g), a(og,h)]`. It converges to `q`, uniformly on compact sets. Let `P_i(g)` be the integral of `[r(g)^-1 z_i(o), a(o,g)]`. Insert the definition of `a_i`. The first term is the integral of `[r(h)^-1 z_i(og), a(og,h)]`, which is `P_i(h)`. In the second term replace `a(og,h)` by `a(o,gh) - r(h)^-1 a(o,g)`. So

`q_i(g,h) = P_i(h) - P_i(gh) + r_2(h)^-1 P_i(g)`.

So `q_i` has the form in Lemma 1, with `p = -P_i`. The continuous functions `G x G -> n_2` of this form are the 2-coboundaries. (For the usual form with a left action take `r_2(gh)q(g,h)` and `r_2(g)p(g)`.) They are the image of a continuous linear map from the Frechet space `C(G,n_2)` to the Frechet space of continuous 2-cocycles. Its image has finite codimension, since the continuous cohomology `H^2(G,n_2)` is the cohomology of the Lie algebra (van Est). So the image is closed, by the open mapping theorem, and the limit `q` is in it. QED

*Proof of Lemma 2.* It says that the reduced first cohomology vanishes. For trivial `U` this is a theorem of A. Guichardet (1972); it is the property `H_T` of Shalom. We give a proof that includes `U`. We use complex functions and take real parts at the end. Let `W = L^2_0(O,mu)` be the space of functions with mean 0. As the action is ergodic, `G` has no invariant vectors in `W` except 0.

*Claim.* Let `G` be a simply connected nilpotent Lie group with a unitary representation `pi` on `W` without invariant vectors. Then there are projections `Q_i` of `W` that commute with `G` and converge strongly to the identity, such that every continuous 1-cocycle of `G` with values in `Q_i W` is a coboundary.

Induction on `dim G`. Let `Z` be the centre and `W = W^Z + W'` the orthogonal sum of the `Z`-invariant vectors and the rest. On `W'` let `E` be the spectral measure of `Z = R^d`; `E(0) = 0`. Let `Q_i'` be the projection for `|lambda| >= 1/i`. It commutes with `G`. Let `nu` be a probability measure on `Z` with a smooth density with compact support. Its Fourier transform is not 1 outside 0 and tends to 0 at infinity, so `|1 - nu^(lambda)| >= c_i > 0` for `|lambda| >= 1/i`. So `J`, the integral of `1 - pi(z)` over `nu`, is invertible on `Q_i' W'`. For a cocycle `b(gh) = b(g) + pi(g)b(h)` we have `b(gz) = b(zg)`, so `(1 - pi(z)) b(g) = (1 - pi(g)) b(z)`. Integrate: `b(g) = (1 - pi(g)) J^-1 (integral of b(z))`. So `b` is a coboundary. On `W^Z` a cocycle satisfies `b(z) = pi(g) b(z)` for all `g`, so `b(z) = 0`, and `b` is a cocycle of `G/Z`, which has no invariant vectors in `W^Z`. Take the projections from the induction there and `Q_i'` on `W'`. This proves the claim.

Now let `U` be a finite-dimensional unipotent `G`-module. It has a filtration by submodules with trivial quotients of dimension 1. By the long exact sequence every 1-cocycle with values in `Q_i W ⊗ U` is a coboundary. By (2), `r(g) a(.,g)` is a cocycle with values in `W ⊗ U`. Apply this to `Q_i a`, and let `i` tend to infinity. The convergence is uniform on compact sets, because `a(.,g)` depends continuously on `g`. QED

## 5. Where it breaks if N has class 3

In the next layer there are cubic terms in `a`, and products of `a` with the function `b`. But `b` is not a cocycle, only up to the quadratic term. For a bounded function `z` with `a(o,g) = z(og) - r(g)^-1 z(o)` one could change the gauge again. For a limit of such functions the `z_i` are unbounded, and after the change of gauge by `z_i` the new `b` grows, while the new `a` tends to 0. Their product need not tend to 0. We guess that the product does tend to 0 if `a(.,g)` grows more slowly than the square root of `|g|`; this is not proved.
