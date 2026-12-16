---
rg: 2
id: thin-self-wreathing-groups-have-no-bounded-h2-proof
kind: route
title: "The diagonal shows that a class loses the factor |X| at every level; the sum over all sections gives cocycles that are bounded and tend to 0 pointwise"
target: thin-self-wreathing-groups-have-no-bounded-h2
requires:
  - contracting-group-that-is-not-amenable
  - multispinal-groups-need-not-be-amenable
---

The two pages under `requires` are used only for the examples in Section 4, not for the theorem.

All coefficients are the real numbers. `H_b^2` is computed from bounded functions on `G`, `G^2`, `G^3` with

    (du)(g,h) = u(h) - u(gh) + u(g) ,
    (dc)(g,h,l) = c(h,l) - c(gh,l) + c(g,hl) - c(g,h) .

`|c|` is the supremum of a bounded function, and the seminorm of a class is the infimum of `|c|` over its cocycles. Homomorphisms induce maps that do not increase it. We use:

- **(A)** `|u| <= |du|` for every bounded function `u` on `G`. For `2u(g) = u(g^2) + (du)(g,g)`, so `2|u| <= |u| + |du|`. (So `H_b^2` is a Banach space, a theorem of Matsumoto and Morita, Proc. Amer. Math. Soc. 94 (1985), 539-544. This short argument is from the reader.)
- **(B)** Restriction to a subgroup of finite index is injective on `H_b^2` (transfer).
- **(C)** Conjugation by an element of `G` acts trivially on `H_b^2(G)`.

## 1. Products

**(1.1)** *Let `A_1, ..., A_r` be groups and `P` their product, with projections `pi_i`. Every class `c` in `H_b^2(P)` is the sum of the classes `pi_i^*(c restricted to A_i)`.*

*Proof.* By induction let `r = 2`, `P = A x B`. Subtract the two pullbacks. The pullback from `A` is 0 on `B`, since `B -> P -> A` is trivial, and the other way round. So we may assume that `c` is 0 on `A` and on `B`, and have to show `c = 0`. Let `w` be a bounded cocycle for `c`. Changing `w` by the coboundary of a bounded function we may assume `w = 0` on `A x A` and on `B x B`. (Take bounded `u` on `A u B` with `du = w` on `A` and on `B`. It satisfies `u(1) = w(1,1)` both times. Extend it by 0.) Let `E` be the central extension of `P` by `R` that belongs to `w`: the set `R x P` with `(s,p)(t,q) = (s + t + w(p,q), pq)`. The maps `a -> (0,a)` and `b -> (0,b)` are homomorphisms on `A` and on `B`. The commutator of `(0,a)` and `(0,b)` is central, `(k(a,b), 1)`. As it is central, `k` is a homomorphism in `a` and in `b`. It is bounded: `(0,a)(0,b) = (w(a,b), ab)` and `(0,b)(0,a) = (w(b,a), ab)`, so `k(a,b) = w(a,b) - w(b,a)`. A bounded homomorphism to `R` is 0. So the two copies commute, and `ab -> (0,a)(0,b) = (w(a,b), ab)` is a homomorphism `P -> E`. This says `w = -dv` for the bounded function `v(ab) = w(a,b)`. QED

## 2. One level, and k levels

Let `W_k` be the group of permutations of the words of length `k` that `G` induces, and `S_k` its kernel. Since `G` is isomorphic to `G wr_X Q`, taking sections at the words of length `k` is an isomorphism from `S_k` to `G^(X^k)`. `S_k` has finite index. For a word `v` of length `k` and `g in G` let `g_v in S_k` be the element with section `g` at `v` and 1 at the other words of length `k`. As `Q` is transitive and all choices of sections occur, for any two words `v, v'` of length `k` there is `h in G` with `h(v) = v'` and `h|v = 1`. Then `h g_v h^-1 = g_(v')`.

Let `c in H_b^2(G)`. By (C) the restriction of `c` to the subgroup `{g_v}`, seen as a class in `H_b^2(G)`, does not depend on `v`. Call it `c_k`. By (1.1)

    (2.1)   c restricted to S_k  =  sum over v in X^k of  pi_v^*(c_k) ,   pi_v(g) = g|v .

**(2.2)** *The seminorm of `c_k` is at most `|X|^(-k)` times that of `c`.* Compose with the diagonal `G -> S_k`, which takes `g` to the element with all sections equal to `g`. On the right side of (2.1) every summand becomes `c_k`, so the result is `|X|^k c_k`. Restriction to `S_k` and composition with the diagonal do not increase the seminorm. QED

## 3. The cocycles b_k

Let `c` be a class with seminorm `N`. Put `M = 2(N + 1)`. By (2.2) there is a bounded cocycle `z_k` for `c_k` with `|z_k| <= |X|^(-k) (N + 1)`. The cocycle rule gives `z_k(1,g) = z_k(1,1) = z_k(g,1)`. Subtract the constant `z_k(1,1)`, which is the coboundary of a constant function. So we may assume

    z_k(1,g) = z_k(g,1) = 0   and   |z_k| <= |X|^(-k) M .

Put

    b_k(g,h)  =  sum over v in X^k of  z_k( g|h(v), h|v ) .

*`b_k` is a cocycle.* We have `(gh)|v = g|h(v) . h|v`. In `(d b_k)(g,h,l)` write the last term `b_k(g,h)` as a sum over the words `l(v)` in place of `v`. Then the terms for each `v` add up to `(d z_k)( g|hl(v), h|l(v), l|v ) = 0`.

*`b_k` represents `c`.* On `S_k` the words `v` are fixed, so `b_k` is the sum of the `pi_v^* z_k`, and by (2.1) it represents the restriction of `c`. By (B) it represents `c`.

*Size.* `|b_k| <= M`. For fixed `g` and `h` only the words `v` with `h|v != 1` contribute, so

    |b_k(g,h)|  <=  M . (share of the words v of length k with h|v != 1)  ->  0 ,

since `G` is thin.

*End of the proof.* `b_k` and `b_0` represent the same class, so there are bounded functions `u_k` with `b_k - b_0 = d u_k`, and by (A) `|u_k| <= 2M`. The functions on `G` with values in `[-2M, 2M]` form a compact space for pointwise convergence. So there is a function `u` such that for every finite set of elements of `G` some `u_k` with arbitrarily large `k` are as near to `u` there as one likes. At fixed `g, h` we get `-b_0(g,h) = (du)(g,h)`. So `b_0 = d(-u)` with `u` bounded, and `c = 0`. QED

## 4. The corollary and the examples

Let `f` be a homogeneous quasimorphism on `G`. Then `df` is a bounded cocycle, so `df = du` with `u` bounded. `f - u` is a homomorphism, and `f` differs from it by a bounded amount. Both are homogeneous, so they are equal. If `G` is perfect, there is no homogeneous quasimorphism except 0, and by Bavard's duality theorem the stable commutator length is 0 on `G`.

*The examples.* In both groups `X` is finite, `Q` is transitive on `X`, and by item 1 of the two theorems `G` is perfect and taking sections is an isomorphism to `G wr_X Q`. *They are thin:* `G` is generated by `Q` and the elements `m(q)`. A section of `q in Q` at a word that is not empty is 1. `m(q)|v` is different from 1 only if `v` is in `Y^k`, or in `Y^(k-1) F` where `k` is the length of `v`. The share of these words is at most `2 (N/|X|)^(k-1)` with `N = |Y| < |X|`, for `|Y|, |F| <= |X|`. It tends to 0. If the shares of `g` and of `h` tend to 0, so does that of `gh`: `(gh)|v != 1` implies `h|v != 1` or `g|h(v) != 1`, and `h` permutes the words of length `k`. The same holds for inverses. QED
