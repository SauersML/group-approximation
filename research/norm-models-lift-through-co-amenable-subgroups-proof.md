---
rg: 2
id: norm-models-lift-through-co-amenable-subgroups-proof
kind: route
title: "Induce the lift from the subgroup and compress it to an almost invariant finite set of cosets"
target: norm-models-lift-through-co-amenable-subgroups
requires: []
---

Let `p : C*(H) -> B` be the lift on `H`. Choose for each coset `x` in `G/H` a representative `r(x)` in `G` and an element `b_x` of `B` with `||b_x|| <= 1` whose image in `B/J` is `u(r(x))`. If `gx = y`, then `r(y)^-1 g r(x)` lies in `H`.

**1. The maps.** For a finite nonempty set `S` of cosets and `g` in `G` let

    f_S(g) = 1/|S| * sum over x in S with gx in S of  b_(gx) p( r(gx)^-1 g r(x) ) b_x*.

**2. `f_S` is positive definite.** For `y, x` in `S` let `P(g)_(y,x) = p(r(y)^-1 g r(x))` if `gx = y`, and 0 otherwise. This is a matrix over `S` with entries in `B`. Let `g_1, ..., g_m` be in `G`. The matrix `[P(g_i^-1 g_j)]` has at the place `((i,y), (j,x))` the entry

    p( r(y)^-1 g_i^-1 g_j r(x) )   if g_i y = g_j x,   and 0 otherwise.

So it splits into blocks, one for each coset `z`, made of the places `(i,y)` with `g_i y = z`. For these put `h_(i,y) = r(z)^-1 g_i r(y)`, an element of `H`. The entries of the block are `p( h_(i,y)^-1 h_(j,x) )`. The matrix `[h_(i,y)^-1 h_(j,x)]` over `C*(H)` is positive, and `p` is completely positive, so the block is positive. Hence `P` is positive definite. With the row `R = |S|^(-1/2) (b_x)_(x in S)` we have `f_S(g) = R P(g) R*`, so `f_S` is positive definite as well.

A positive definite function on `G` with values in `B` extends to a completely positive map on `C*(G)` with values in `B`. We call it `f_S` too. Moreover `f_S(1) = 1/|S| * sum over x in S of b_x b_x* <= 1`.

**3. Unital.** The image of `f_S(1)` in `B/J` is 1, so `c = 1 - f_S(1)` is a positive element of `J`. Let `s` be a state of `C*(G)`. Then `F_S(a) = f_S(a) + s(a) c` is unital and completely positive, and it agrees with `f_S` modulo `J`.

**4. Modulo `J`.** Each summand in 1 goes to `u(r(gx)) u(r(gx)^-1 g r(x)) u(r(x))* = u(g)`. So `F_S(g)` goes to `q_S(g) u(g)`, where `q_S(g)` is the share of the `x` in `S` with `gx` in `S`.

**5. The limit.** `G` is countable and `H` is co-amenable, so there is a sequence of sets `S_k` with `q_(S_k)(g) -> 1` for every `g` in `G`. The maps `F_(S_k)` modulo `J` are contractions and converge to `u` on the group ring, so they converge to `u` pointwise in norm on `C*(G)`. The algebra `C*(G)` is separable, and for a separable domain the unital completely positive maps into `B/J` that have unital completely positive lifts are closed under pointwise limits in norm (Arveson, Notes on extensions of C\*-algebras, 1977). So `u` has such a lift. This proves the theorem.

**6. Corollary 1.** An operator-norm model of `G` is a homomorphism `u` as in the theorem, for the given `B` and `J`. Its restriction to `H` is a model of `H`.

**7. Corollary 2.** Let `F` be a countable free group with a surjection onto `G`, and let `K` be the kernel of `C*(F) -> C*(G)`. Apply the theorem to `B = C*(F)`, `J = K` and the identity of `C*(G) = C*(F)/K`. As `C*(H)` has the lifting property, the restriction to `H` lifts. So there is a unital completely positive map `t : C*(G) -> C*(F)` that is a right inverse of the quotient map. Let `v : C*(G) -> D/I` be any unital completely positive map into a quotient of a unital C\*-algebra `D`. `C*(F)` has the lifting property (Kirchberg), so the composition `C*(F) -> C*(G) -> D/I` has a unital completely positive lift `w`. Then `w t` is a lift of `v`. QED
