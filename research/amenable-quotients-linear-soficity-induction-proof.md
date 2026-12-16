---
rg: 2
id: amenable-quotients-linear-soficity-induction-proof
kind: route
title: Induce an approximation of the kernel over a Folner set of the quotient, with a separation constant that does not depend on the Folner set
target: amenable-quotients-preserve-linear-soficity-every-field
requires:
  - linear-sofic-separation-one-half-over-every-field
---

Write `p : G -> A` for the quotient map and choose a map `s : A -> G` with `p(s(a)) = a`. For `g` in `G` and `b` in `A` put `c(g, b) = s(p(g) b)^(-1) g s(b)`. This is an element of `N`, and

`c(gh, b) = c(g, p(h) b) c(h, b)`.   (1)

We show that `G` is K-linear sofic with `delta_g = 1/4` for all `g != 1`. Let `E` be a finite subset of `G` and `0 < eps < 1/4`; we may assume that `1` is in `E`.

**The set B.** Since `A` is amenable, there is a finite nonempty set `B` in `A` such that for every `a` in `p(E)` and in `p(E) p(E)` at most `eps |B|` elements `b` of `B` have `ab` outside `B`. For each `a` in `A` the partial map `b -> ab` on `B` is injective, so it extends to a permutation `sigma_a` of `B` with `sigma_a(b) = ab` whenever `ab` is in `B`. In particular
`sigma_1` is the identity.

**The map Phi.** Let `F` be the finite set of all `c(g, b)` with `g` in `E` or in `EE` and `b` in `B`. By part 2 of the required claim there are `n` and `phi : N -> GL_n(K)` with `phi(1) = 1`, with `rank(phi(x) phi(y) - phi(xy)) <= eps n` for `x, y` in `F`, and with `rank(phi(x) - 1) >= (1/2 - eps) n >= n/4` for `x != 1` in `F`. Let `V` be the space
with basis `e_b`, `b` in `B`, tensored with `K^n`, and define `Phi : G -> GL(V)` by

`Phi(g)(e_b tensor v) = e_(sigma_(p(g))(b)) tensor phi(c(g, b)) v`.

This is invertible, since it permutes the blocks `V_b = e_b tensor K^n` and is invertible on each. The dimension of `V` is `|B| n`.

**Multiplicativity.** Let `g, h` be in `E`. Call `b` in `B` good if `p(h) b` and `p(gh) b` are in `B`. At most `2 eps |B|` elements are not good. For good `b`, by (1) with `x = c(g, p(h) b)` and `y = c(h, b)`, both in `F`,

`(Phi(g) Phi(h) - Phi(gh)) (e_b tensor v) = e_(p(gh) b) tensor (phi(x) phi(y) - phi(xy)) v`.

So the restriction of `Phi(g) Phi(h) - Phi(gh)` to `V_b` has rank at most `eps n` for good `b`, and at most `n` for the others. The rank of a map on `V` is at most the sum of the ranks of its restrictions to the `V_b`. So the rank is at most `3 eps |B| n`.

**Separation, `g != 1` in `E` with `p(g) = 1`.** Then `Phi(g)` maps each `V_b` to itself by `phi(c(g, b))`, and `c(g, b) = s(b)^(-1) g s(b)` is a nontrivial element of `F`. So `rank(Phi(g) - 1) >= |B| n/4`. Here it matters that the bound for `phi(x)` is the same for all `x != 1` in `F`: the conjugates `s(b)^(-1) g s(b)` vary with `B`.

**Separation, `g` in `E` with `a = p(g) != 1`.** If `ab` is in `B`, then `sigma_a(b) = ab != b`. So `sigma_a` moves at least `(1 - eps) |B|` elements. Choose `T` in `B` with `T` and `sigma_a(T)` disjoint and `|T| >= (1 - eps) |B|/3`: take every second element of each cycle of length `r >= 2`, that is `floor(r/2) >= r/3` elements. For `v` in the sum of the `V_b`
with `b` in `T`, the component of `(Phi(g) - 1) v` in the sum of the `V_b` with `b` in `sigma_a(T)` is `Phi(g) v`. So `Phi(g) - 1` is injective on a space of dimension `|T| n`, and `rank(Phi(g) - 1) >= (1 - eps) |B| n/3 >= |B| n/4`.

Since `eps` was arbitrary, `G` is K-linear sofic. QED
