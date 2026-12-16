---
rg: 2
id: hyperlinear-groups-are-left-right-sofic-proof
kind: route
title: A unitary frame and a random vector give commuting exact models, and random half-spaces turn vectors into finitely many labels
target: hyperlinear-groups-are-left-right-sofic
requires:
  - gkp-sofic-action-toolkit
  - product-free-set-actions-reduce-to-left-right-actions
  - gkp-wreath-permanence-theorem
---

**Definitions.** `tr` is the normalized trace on `M_d` and `||T||_2 = tr(T*T)^(1/2)`.

*Hyperlinear.* For all finite `W` in `Q` and `delta > 0` there are arbitrarily large `d` and a map `sigma : Q -> U(d)` with `sigma(1) = 1`,
`||sigma(g) sigma(h) - sigma(gh)||_2 < delta` for `g, h` in `W`, and `|tr sigma(g)| < delta` for `g` in `W`, `g != 1`. (Replace `sigma` by `sigma (x) 1_m` to make `d` large.)

*Sofic action* (GKP, Definition 2.1). It is enough to find, for all finite `F_0` in `G = F x F'`, finite `E` in `Q` and `eps > 0`, a finite set `A`, a homomorphism `Phi : G -> Sym(A)`, a finite set `B`, a subset `S` of
`A` with `|S| > (1-eps)|A|`, and for each `a` in `A` a map `pi_a : E -> B` such that for `a` in `S`

* (I) `pi_a` is injective;
* (E) `pi_(Phi(g)a)(x) = pi_a(g^(-1).x)` whenever `g` is in `F_0` and `x` and `g^(-1).x` are in `E`.

Here `g^(-1).x = phi_1(u)^(-1) x phi_2(v)` for `g = (u,v)`. Fix `F_0`, `E`, `eps`.

**Step 1: constants.** Choose `k` with `|E|^2 (2/3)^k < eps/8`. Then choose `delta > 0` small and after it `d` large, depending on `F_0, E, eps, k`, as needed in Step 3. Let `W_0` be the finite subset of `Q`
that consists of `1`, `E` and the images of all letters and all subwords of the words in `F_0`, and let `W` be the set of all products of at most four elements of `W_0` and `W_0^(-1)`. Take `sigma` for `W` and `delta`.

**Step 2: a measured model.** Let `lambda : F -> U(d)` and `rho : F' -> U(d)` be the homomorphisms with `lambda(a) = sigma(phi_1(a))` and `rho(b) = sigma(phi_2(b))` on free generators.
Let `X = U(d)` with Haar probability measure, `Y` the unit sphere of `C^d` with its invariant probability measure, and let `G` act on `X x Y` by

    (u,v)(s,p) = (lambda(u) s, rho(v) p).

This is a measure-preserving action, since the two coordinates are moved separately.

Let `h = (h_1, ..., h_k)` be vectors in `C^d`, and let `f = f_h : C^d -> {0,1}^k` have `j`-th coordinate `1` if `Re<z, h_j> >= 0` and `0` otherwise. For `x` in `E` put

    f_x(s,p) = f(s^(-1) sigma(x) p).

**Step 3: the labels work for most points.** Take `h_1, ..., h_k` independent and uniform on the sphere, and independent of `(s,p)`. For unit vectors `z, z'` at real angle `theta` in `[0, pi]`, that is
`cos(theta) = Re<z,z'>`, the probability that a random real hyperplane separates them is `theta/pi`. So

* (a) `P(f(z) != f(z')) <= k theta/pi <= k ||z - z'||/2`, because `||z - z'|| = 2 sin(theta/2) >= 2 theta/pi`;
* (b) `P(f(z) = f(z')) = (1 - theta/pi)^k`, which is at most `(2/3)^k` if `|Re<z,z'>| <= 1/2`, because then `theta >= pi/3`.

Multiplying `z` and `z'` by `s^(-1)` does not change the angle.

*Equivariance.* Let `g = (u,v)` in `F_0` and `x`, `y = g^(-1).x` in `E`. Then

    f_x(g(s,p)) = f( s^(-1) lambda(u)^(-1) sigma(x) rho(v) p ),      f_y(s,p) = f( s^(-1) sigma(y) p ).

Let `T = lambda(u)^(-1) sigma(x) rho(v) - sigma(y)`. As `sigma(1) = 1`, we have `||sigma(q)^(-1) - sigma(q^(-1))||_2 < delta` for `q` and `q^(-1)` in `W`. Multiplication by unitaries preserves `||.||_2`. So induction on the word length
gives `||T||_2 <= C delta`, where `C` depends only on `F_0`. As `integral of ||Tp||^2 dp = ||T||_2^2`, (a) and the Cauchy--Schwarz inequality give
`P(f_x(g(s,p)) != f_y(s,p)) <= k C delta/2`.

*Injectivity.* Let `x != x'` in `E` and `V = sigma(x')* sigma(x)`, a unitary. Then `<sigma(x)p, sigma(x')p> = <Vp,p>`, and

    integral of |<Vp,p>|^2 dp = (|Tr V|^2 + Tr(V V*)) / (d(d+1)) <= |tr V|^2 + 1/d,

the trace of `V (x) V*` on the symmetric square of `C^d`, divided by its dimension. Also `|tr V| <= |tr sigma(x'^(-1) x)| + ||V - sigma(x'^(-1)x)||_2 <= 3 delta`. By Chebyshev `|<Vp,p>| > 1/2` has probability at most
`4(9 delta^2 + 1/d)`. With (b), `P(f_x(s,p) = f_(x')(s,p)) <= 4(9 delta^2 + 1/d) + (2/3)^k`.

Add these bounds over all `g`, `x` and all pairs `x, x'`. The sum is at most `|F_0||E| k C delta/2 + 4|E|^2 (9 delta^2 + 1/d) + eps/8`. Choose `delta` and then `d` so that it is less than `eps/4`. By Fubini there is a fixed choice of `h` such that, for the measure on `X x Y`, all the following hold off a set
of measure less than `eps/4`:

* (I') `f_x(s,p) != f_(x')(s,p)` for `x != x'` in `E`;
* (E') `f_x(g(s,p)) = f_y(s,p)` for `g` in `F_0` and `x`, `y = g^(-1).x` in `E`.

**Step 4: finite sets.** `X` and `Y` are standard nonatomic probability spaces. Identify each with `[0,1)` with Lebesgue measure. A *dyadic permutation of level `n`* permutes the `2^n` dyadic intervals of length `2^(-n)` by translations. It is also one of each higher level. By Halmos' weak
approximation theorem (*Lectures on Ergodic Theory*, 1956) dyadic permutations are dense in the group of measure-preserving automorphisms with the weak topology, in which `T_m -> T` means that the measure of the symmetric difference of `T_m D` and `T D` tends to `0` for each measurable `D`.
This is a topological group.

For each free generator that occurs in `F_0` choose dyadic permutations that converge weakly to its action on `X`, or on `Y`; let the other generators act trivially. Since `F` and `F'` are free, this defines actions `Phi_m` of `F` on `X` and of `F'` on `Y`, so an action of `G` on `X x Y`. For each `g` in `F_0`
the two coordinates of `Phi_m(g)` converge weakly to those of `g`. So `Phi_m(g)` converges weakly to `g` on `X x Y`: this is clear on rectangles, and finite unions of rectangles are dense in the measure algebra. Hence `f_x o Phi_m(g)` differs from `f_x o g` on a set whose measure tends to `0`, as `f_x` has finitely many values.

Let `eta > 0`. Choose `m` such that these measures are at most `eta` for `g` in `F_0`, `x` in `E`. Then choose `n` so large that all chosen dyadic permutations have level at most `n`, and that for each `x` in `E` there is a function `f'_x` with values in `{0,1}^k`, constant on the products of
dyadic intervals of level `n`, that differs from `f_x` on a set of measure at most `eta`. Since `Phi_m(g)` preserves the measure, `f'_x o Phi_m(g)` differs from `f_x o g` on a set of measure at most `2 eta`.

Let `A` be the set of the `4^n` products of two dyadic intervals of level `n`. `G` acts on `A` through `Phi_m`; call this `Phi`. Put `B = {0,1}^k` and let `pi_a(x)` be the value of `f'_x` on `a`. By (I') and (E'), conditions (I) and (E) hold for all `a` outside a set of
proportion at most `eps/4 + 2|E| eta + 3|F_0||E| eta`. For small `eta` this is less than `eps`. So the action is sofic, and `Phi` is a homomorphism.

**The converse.** Let `phi_1`, `phi_2` be onto, and let `Phi_i : G -> Sym(A_i)` be homomorphisms with maps `pi^i_a : E_i -> B_i` and sets `S_i` that satisfy (I) and (E), for finite sets `F_i` and `E_i` that increase to `G` and `Q`
and for `eps_i -> 0`. (GKP ask for (E) only when `Phi(g)a` is also in `S`; this is enough here.) Extend `pi^i_a` arbitrarily to `a` outside `S_i`. Put `c_i(a) = pi^i_a(1)`.

*A state.* Let `g` be in `G` and let `i` be large. For `a` in `S_i` with `Phi_i(g)a` in `S_i`, which excludes a proportion of at most `2 eps_i`, (E) with `x = g.1` gives `pi^i_(Phi_i(g)a)(g.1) = c_i(a)`. By (I) at the point `Phi_i(g)a`, `c_i(Phi_i(g)a) = c_i(a)` holds
if and only if `g.1 = 1`. In `l^2(A_i) (x) l^2(B_i)`, where `G` acts through `Phi_i` on the first factor, let `v_i = |A_i|^(-1/2) sum_a delta_a (x) delta_(c_i(a))`, a unit vector. Then

    <g v_i, v_i> = |{a : c_i(Phi_i(g)a) = c_i(a)}| / |A_i|  ->  omega(g), where omega(u,v) = 1 if phi_1(u) = phi_2(v), and 0 otherwise.

*Tensor products.* The representation of `G` on this space is finite-dimensional. So it is a product of commuting representations of `C*(F)` and `C*(F')` with finite-dimensional images, and it is continuous for the minimal tensor norm. Hence `omega` is a limit of states of
`C*(F) (x)_min C*(F')`, so it is one. As `F` is free and `phi_2` is onto, there is a homomorphism `theta : F -> F'` with `phi_2 theta = phi_1`. Compose with `id (x) theta`: the function that is `1` if `phi_1(u) = phi_1(w)` and `0` otherwise defines a state
of `C*(F) (x)_min C*(F)`. Identify the second factor with its opposite algebra by `w -> w^(-1)`. Let `tau` be the trace on `C*(F)` with `tau(u) = 1` if `phi_1(u) = 1` and `0` otherwise. We have shown that `a (x) b^op -> tau(ab)` is continuous on
`C*(F) (x)_min C*(F)^op`.

*Kirchberg's theorem* (Brown and Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Theorem 6.2.7): then `tau` is an amenable trace, that is, there are unital completely positive maps `psi_n : C*(F) -> M_(d_n)` with
`||psi_n(ab) - psi_n(a) psi_n(b)||_2 -> 0` and `tr psi_n(a) -> tau(a)` for all `a, b`. (`C*(F)` is separable, so a sequence is enough.)

*Microstates.* Let `r : Q -> F` be a section of `phi_1` with `r(1) = 1`. For `q, q'` in `Q` let `m = r(qq')^(-1) r(q) r(q')`, an element of the kernel of `phi_1`. As `psi_n(m)` is a contraction and `tr psi_n(m) -> 1`, `||psi_n(m) - 1||_2 -> 0`. So
`||psi_n(r(q)) psi_n(r(q')) - psi_n(r(qq'))||_2 -> 0`. Also `||psi_n(r(q))* psi_n(r(q)) - 1||_2 -> 0`, so the contraction `psi_n(r(q))` is close in `||.||_2` to a unitary, the unitary part of its polar decomposition in `M_(d_n)`. For `q != 1` the traces tend to `tau(r(q)) = 0`.
So `Q` is hyperlinear.

**Consequences.** (1) Hyperlinearity passes to subgroups, so by the theorem every finitely generated subgroup of the Goursat quotient is left-right sofic. Apply the Goursat reduction in `product-free-set-actions-reduce-to-left-right-actions`. (2) is the theorem
applied to the group of Burton and Juschenko. (3) Free groups are residually finite, so `F x F'` is sofic, and GKP, Theorem 3.6 (`gkp-wreath-permanence-theorem`), applies to sofic `L`, the sofic group `F x F'` and the sofic action on `Q`. QED
