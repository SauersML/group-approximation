---
rg: 2
id: climbing-number-zero-without-amenable-quotient-proof
kind: route
title: "Full groups of BS(1,2) x Z^2 multiply every generator by a long translation; in the free group a strict maximum on a b-orbit is rare, and powers do the rest"
target: climbing-number-zero-without-amenable-quotient
requires:
  - climbing-number-of-no-u-turn-moves
---

From `climbing-number-of-no-u-turn-moves` we use the definition of the climbing number and item 4 of Theorem 1 there.

## Theorem 1

**The amenable group.** Let `B = <t, x | t x t^(-1) = x^2>`. It acts on the line by `t(y) = 2y`, `x(y) = y + 1`. Let `Q = B x Z^2`, where `Z^2` acts trivially on the line. `Q` is solvable, so elementary amenable. Put `C = {q in Q : q(0) > 0}`. Every `q` acts by `q(y) = m_q y + q(0)` with `m_q > 0`. So `q q'(0) = m_q q'(0) + q(0)`, and `C` is a semigroup without 1. For each `d` in `Q` the number `(d x^n)(0) = m_d n + d(0)` is positive for all large `n`. Finally `x = [t, x]`.

**The space.** There is a nonempty closed shift invariant set of functions `B -> {0,1}` on which `B` acts freely (Gao, Jackson and Seward; Aubrun, Barbieri and Thomassé, https://arxiv.org/abs/1507.03369, Theorem 2.4). Let `X_1` be a minimal closed invariant subset. It is infinite, and it has no isolated point, since the orbit of an isolated point would be open, with closed invariant complement, so all of `X_1`, and an infinite discrete space is not compact. So `X_1` is a Cantor space. Let `X_2` be the free minimal subshift of `Z^2` of Elek and Monod, https://arxiv.org/abs/1201.0257, Theorem 1 and comment 3, whose topological full group contains a nonabelian free group. `Q` acts on `X = X_1 x X_2` by `(g, v)(x_1, x_2) = (g x_1, v x_2)`. This action is free and minimal. It is expansive, since the two factors are subshifts.

**The group.** Let `[[X]]` be the topological full group: all homeomorphisms `f` of `X` for which there is a continuous map `c_f : X -> Q` with `f(y) = c_f(y) y`. It takes finitely many values, and it is unique since the action is free. It satisfies `c_(fg)(y) = c_f(g y) c_g(y)`. Let `G` be the commutator subgroup of `[[X]]`.

* By Kerr and Naryshkin, https://arxiv.org/abs/2107.05273, Theorem A, the action is almost finite (on a Cantor space this agrees with the definition of Matui, see their Section 2), and then `G` is simple and equal to the alternating group `A(X)` of Nekrashevych (see their introduction, which cites Matui, *Topological full groups of one-sided shifts of finite type*, Theorem 4.7, and Nekrashevych, https://arxiv.org/abs/1511.08241, Theorem 4.1).
* `A(X)` is finitely generated, since the action is expansive and all orbits are infinite (Nekrashevych, Theorem 5.6).
* `G` is not amenable: the full group of `X_2` acts on `X` through the second factor, so `[[X]]` contains a nonabelian free group, and `G` contains its commutator subgroup.
* `x = [t, x]` is in `G`.

**The moves.** Let `E` be a finite set that generates `G`. The set `D` of all values of `c_f`, `f` in `E`, is finite. Choose `n >= 1` such that `d x^n` is in `C` for all `d` in `D`, and put

    P = { x^n } u { f x^n : f in E }.

`P` generates `G`. For `p` in `P` all values of `c_p` are in `C`, since `c_(f x^n)(y) = c_f(x^n y) x^n`. By the formula for `c_(fg)` this also holds for all products of elements of `P`. In particular 1 is not such a product.

**The models.** Fix a point `y_0` in `X`. Let `V` be a finite subset of `Q` that is almost invariant under multiplication from the left by the finitely many values of the maps `c_p`, `p` in `P`, and by their inverses. Such sets exist with arbitrarily small error, because `Q` is amenable. Identify `q` in `V` with the point `q y_0`. The move `p` sends `q` to `c_p(q y_0) q`. This is injective on `V`, and for all but few `q` the image is in `V`. Change `p` at the other points so that it becomes a bijection of `V`. If a word in the moves and their inverses is 1 in `G`, then it fixes each `q` in `V` for which the path stays among unchanged points, and these are all but few. So `V` with the uniform weight is an `eps`-action of `(G, P)`, with `eps` as small as we like.

Let `h(q) = q^(-1)(0)` for `q` in `V`. For all but few `q` and all `p` in `P` the move `p` sends `q` to `cq` with `c` in `C`. Then `c^(-1)(0) < 0`, and since `q^(-1)` is increasing on the line, `h(cq) = q^(-1)(c^(-1)(0)) < q^(-1)(0) = h(q)`. So `rises(h)` tends to 0 and `falls(h)` tends to `|P|`, and `kappa(G, P) = 0`. QED

## Theorem 2

**The semigroup.** Let `S_a` be the set of all reduced words whose first move is `a` and whose last move is not `a^(-1)`. If `v, v'` are in `S_a`, then in the product `v v'` nothing cancels, since the last move of `v'` is not `a^(-1)` and the first move of `v` is `a`. So the product is in `S_a`, and `S_a` is a semigroup without 1. Written out, the eight words are

    a,  b a^(-1) b a,  b^(-1) a^(-1) b a,  b^2 a^(-1) b a,  b^(-2) a^(-1) b a,  b a^(-1) b^(-1) a,  b^(-1) a^(-1) b^(-1) a,  b a^(-2) b a.

They are in `S_a`. They generate `F`, since `(b^2 s)(b s)^(-1) = b`.

**First inequality.** Take an action of `F` on a finite set with the uniform weight `mu`, and a function `h`. Let `R = rises(h)`, let `r_0` be the weight of the rises of the move `a`, `r_1` the sum of the weights of the rises of the four moves `b^k s`, `k = 1, -1, 2, -2`, and `r_2, r_3, r_4` those of `b s^(-1)`, `b^(-1) s^(-1)`, `b a^(-2) b a`. Let `c_a` and `c_b` be the weights of the sets where `h(ax) != h(x)` and where `h(bx) != h(x)`. We show

    max(c_a, c_b) <= 2/3 + 2R.                                                          (1)

*(i)* Let `M` be the set of all `u` with `h(b^k u) < h(u)` for `k = 1, -1, 2, -2`. The sets `M, bM, b^2 M` are disjoint: otherwise there are `u` and `b^k u`, both in `M`, with `k` in `{1, 2}`, and each of the two values of `h` is smaller than the other. So `mu(M) <= 1/3`. Let `h(sx) > h(x)`, and suppose that none of the moves `b^k s` rises at `x`. Then `h(b^k s x) <= h(x) < h(sx)` for the four `k`, so `sx` is in `M`. Hence

    alpha := mu{ h(sx) > h(x) } <= 1/3 + r_1.

*(ii)* Let `h(bx) > h(x)`. The move `b s^(-1)` sends `sx` to `bx`. If it does not rise there, then `h(sx) >= h(bx) > h(x)`. So `mu{ h(bx) > h(x) } <= alpha + r_2`. In the same way `mu{ h(b^(-1)x) > h(x) } <= alpha + r_3`, and this is also the weight of the falls of `b`. So `c_b <= 2 alpha + r_2 + r_3`.

*(iii)* Let `h(sx) < h(x)`. If `b s^(-1)` does not rise at `sx`, then `h(bx) <= h(sx) < h(x)`, a fall of `b`. So `beta := mu{ h(sx) < h(x) } <= r_2 + alpha + r_3`.

*(iv)* Let `u = sx` and `h(a^(-1)u) > h(u)`, a fall of `a` at the point `a^(-1)u`. The move `b a^(-2) b a` sends `x` to `b a^(-1) u`. If it does not rise at `x`, and if `h(x) <= h(u)`, then `h(b a^(-1) u) <= h(x) <= h(u) < h(a^(-1)u)`, a fall of `b` at `a^(-1)u`. So the falls of `a` have weight at most `r_4 + beta + (alpha + r_3)`, and `c_a <= r_0 + r_4 + 2 alpha + r_2 + 2 r_3`.

With (i) both bounds are at most `2/3 + 2(r_0 + r_1 + r_2 + r_3 + r_4) = 2/3 + 2R`.

**Powers.** The number `2/3` in (1) does not go away for small `R`. But (1) holds for all actions and all functions, so also for powers. Let `c > 0` be one of `c_a, c_b`, and let `L` be the least integer with `L >= 2/c`; so `L <= 3/c`. Let `F` act on `X^L` diagonally, and let `H` be a function on `X^L` that orders its points lexicographically by `(h(x_1), ..., h(x_L))`. `H` changes under a move exactly if `h` changes at some coordinate, so the weight of change is `1 - (1-c)^L >= 1 - exp(-2)`. A rise of `H` needs a rise of `h` at some coordinate, so `rises(H) <= L R`. By (1)

    1 - exp(-2) <= 2/3 + 2 L R <= 2/3 + 6R/c,       so       c <= 6R/(1/3 - exp(-2)) < 30.4 R.

The eight words contain 16 letters `a` or `a^(-1)` and 16 letters `b` or `b^(-1)`. If `h` changes under a word, it changes at one of its letters. So `falls(h) <= 16 c_a + 16 c_b <= 973 R`.

**Errors.** Let `eps` be so small that the relations used here are in the list. Let `b` be the bijection `(b^2 s)(b s)^(-1)`. Outside a set of weight `C eps` each of the eight moves is the given word in the bijections `a, b`, and these change the weight by at most `C eps`. So (1) holds with an error `C eps`. On `X^L` with the product weight the error is at most `C L eps`. So `1 - exp(-2) <= 2/3 + 2 L R + C L eps`, and with `L <= 3/c` we get `c <= 30.4 R + C eps`, where `C` does not depend on `c`. Hence `falls(h) <= 973 rises(h) + C eps` for all small `eps`, and `kappa(F, P) >= 1/1000`. QED

*The corollary.* Suppose that there is a random total order on `F`, with law invariant under right multiplication, in which `p g < g` for all `p` in `P` and all `g`. Compare `g` and `v g` in place of `h(x)` and `h(v x)`, and probabilities in place of weights: read `h(ux) < h(wx)` as `u < w` in the random order. To move the base point from `x` to `gx` is then right multiplication by `g`. The proof of (1) uses only that `x -> a x` and `x -> b x` preserve the weight, which is now the invariance of the law. There are no rises, so `R = 0`, and `a` changes everything, so `c_a = 1`. But (1) says `c_a <= 2/3`. QED

*Amenable quotients.* Since `kappa(F, P) > 0`, by item 4 of the cited theorem the image of the semigroup of `P` in each amenable quotient is a group. It contains the image of `P`, so it is the whole quotient.

## The example

With the given maps `ab(y) = 3y + 4` and `ba(y) = 3y + 2`. So `[a,b] = (ab)(ba)^(-1)` is `y -> y + 2`, and `w(y) = (y - 4)/3 + 2 = (y + 2)/3`. The maps generate a solvable group of affine maps `y -> m y + r` with `m > 0`, and those with `r > 0` form a semigroup without 1 that contains the images of `a, b, w`. So the image of the semigroup of `P` is not a group, and `kappa(F, P) = 0` by item 4 of the cited theorem. `P` generates `F`. In an abelian quotient `abw = 1`, so there the inverses of `a, b, w` are products of moves. QED

## The converse in question 1

Let `G` act on a probability space `(Z, mu)` and preserve `mu`. Suppose that the orbit relation `R` is amenable, and that on each orbit there is a weak order, depending measurably on the orbit, such that `p z <= z` for all `p` in `P` and almost all `z`, and `p z < z` for some `p` and a set of `z` of positive measure. Then `kappa(G, P) = 0`.

*Proof.* By Connes, Feldman and Weiss, `R` is up to a null set the union of an increasing sequence of relations `R_n` with finite classes. For large `n` the points `p z` and `z` are in the same class of `R_n`, for all `p` in `P` and all `z` outside a set of small measure. Take a large finite sample of independent random points `z_1, ..., z_N` of `Z`, and let `V` be the disjoint union of the classes of the `z_k`, where each point of the class of `z_k` has the weight `1/(N m_k)` and `m_k` is the size of this class. Since `R_n` preserves `mu`, the average over `V` of a bounded measurable function of `z` is close to its integral, for large `N`. Let `p` act on `V` as on `Z` where it stays in the class, and complete it in each class to a bijection. Then the weight is invariant, and the relations of `G` hold outside a set of small weight. Let `h` be a function on `V` that gives on each class its weak order. Then `rises(h)` is small and `falls(h)` is at least a positive constant. QED
