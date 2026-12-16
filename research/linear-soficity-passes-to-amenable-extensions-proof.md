---
rg: 2
id: linear-soficity-passes-to-amenable-extensions-proof
kind: route
title: Tensor powers of a model plus the identity move half of the Jordan blocks, and an induced model over a Folner set does the rest
target: linear-soficity-passes-to-amenable-extensions
requires: []
---

## 1. Amplification

For an invertible matrix `A` of size `n` over `K`, decompose it over the algebraic closure into Jordan blocks. Choose a block at random, with probability proportional to its size, and let `(lambda, s)` be its eigenvalue and its size. Let `t(A)` be the probability of `(1,1)`, and `pi(A) = 1 - t(A)`.
The dimension of `ker(1 - A)` is the number of blocks with eigenvalue `1`, so it is `n` times the expectation of `1/s` over the event `lambda = 1`. So

    pi(A)/2  <=  rk(1 - A)/n  <=  pi(A).                                             (1)

**Claim.** `pi(B (x) D) - 1/2 >= (1 - 2 pi(B)) (pi(D) - 1/2)`. Choose a random block `(mu, a)` of `B` and, independently, a random block `(lambda, s)` of `D`, and then a random block of the tensor product of the two. This is a random block of `B (x) D`. If `(mu, a) = (1,1)`, it is `(lambda, s)`. If `(mu, a) != (1,1)` and
`(lambda, s) = (1,1)`, it is `(mu, a)`, which is not `(1,1)`. So `t(B (x) D) <= (1 - pi(B)) t(D) + pi(B) (1 - t(D))`. Subtract `1/2`: `t(B (x) D) - 1/2 <= (1 - 2 pi(B)) (t(D) - 1/2)`. This is the claim.

Now let `B = A + 1_n` (block sum). Then `pi(B) = pi(A)/2 <= 1/2`, so the factor `1 - 2 pi(B)` is not negative. By induction `pi(B^((x)k)) >= 1/2 - (1 - 2 pi(B))^k / 2`, and by (1)

    rk(1 - B^((x)k)) >= (1/4 - (1 - pi(A))^k / 4) dim.

Let `S` be finite, `delta > 0`, and `eps > 0` the minimum of `eps(a)`, `1 != a in S`. Choose `k` with `(1 - eps)^k <= 1/5`, and a model `phi` for `S` and `delta/k`. Let `phi'(a) = (phi(a) + 1_n)^((x)k)`. By (1), `pi(phi(a)) >= eps`, so `rk(1 - phi'(a)) >= dim/5` for `1 != a in S`. In the normalized rank, `X^((x)k)` and `Y^((x)k)` differ by at
most `k` times the difference of `X` and `Y`: change one factor at a time. So the defect of `phi'` is at most `delta`.

## 2. Amenable extensions

Let `S <= G` be finite, `1 in S`, and `delta in (0, 1/2)`. Let `sigma : G/E -> G` be a section, and write `g^` for the image of `g` in `G/E`. For `g in G`, `s in G/E` let `c(g,s) = sigma(g^ s)^-1 g sigma(s) in E`. Then `c(gh,s) = c(g, h^ s) c(h,s)`. As `G/E` is amenable, there is a finite set `Y <= G/E` such that for every `g in S` the set
`Y_g = {s in Y : g^ s in Y}` has at least `(1 - delta)|Y|` elements. Let `phi : E' -> GL_m(K)` be a model with constant `1/5` and defect `delta` for a finite set `E' <= E` that contains all `c(g,s)`, `g in S`, `s in Y`. For `g in S` let `rho(g)` be the operator on `K^Y (x) K^m` with

    rho(g)(e_s (x) v) = e_(g^ s) (x) phi(c(g,s)) v     for s in Y_g,

and `e_s (x) v -> e_(tau s) (x) v` for `s in Y - Y_g`, where `tau` is a bijection of `Y - Y_g` onto `Y - g^ Y_g`. It is invertible.

- *Defect.* Let `g, h, gh in S`. If `s in Y_h` and `h^ s in Y_g`, then `s in Y_gh`, and on `e_s (x) K^m` the operators `rho(gh)` and `rho(g) rho(h)` are `phi(c(g, h^ s) c(h,s))` and `phi(c(g, h^ s)) phi(c(h,s))`; their difference has rank at most `delta m`. At most `2 delta |Y|` elements `s` do not satisfy this. So the defect is at most `3 delta |Y| m`.
- *Displacement, `1 != g in S n E`.* Then `Y_g = Y`, and `rho(g)` is the block sum of the `phi(sigma(s)^-1 g sigma(s))`, so `rk(1 - rho(g)) >= |Y| m / 5`.
- *Displacement, `g in S - E`.* `rho(g)` permutes the blocks `e_s (x) K^m`. A block that is mapped to itself has `s in Y - Y_g`, since `g^ s != s`; there are at most `delta |Y|` of them. On a cycle of `l >= 2` blocks a fixed vector is determined by its component in one block, so `1 - rho(g)` has rank at least `(l-1) m >= l m / 2`. So
  `rk(1 - rho(g)) >= (1 - delta) |Y| m / 2 >= |Y| m / 4`.

So `G` is linear sofic over `K` with constant `1/5`.

## 3. Directed unions, finite fields

The definition involves one finite set at a time, and by item 1 the same constant works for all groups of the family. Over a finite field, `GL_n(K)` is a finite group and the normalized rank of `g - h` is a bi-invariant metric on it with values in `[0,1]`, so the models show that the group is weakly sofic.
