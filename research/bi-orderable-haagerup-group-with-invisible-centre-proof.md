---
rg: 2
id: bi-orderable-haagerup-group-with-invisible-centre-proof
kind: route
title: "Units congruent to 1 replace the commutator relations; then the same turn of the plane, one sum of two functions, and moving s to a rational number"
target: bi-orderable-haagerup-group-with-invisible-centre
requires:
  - bi-orderable-group-with-invisible-centre
---

Notation as on the claim page. `I = sR` is the ideal of all elements of `R` that are 0 for `s = 0`. Every element of `1 + I` is a unit of `R`: numerator and denominator have constant term 1. `G~` is the universal cover of `SL(2,`**R**`)`. For `r in `**R** and a real vector `u` in the plane let `T(u,r)(v) = v + r(v,u)u`, where `(v,u)` is the determinant with the columns `v, u`, and let `T~(u,r)` be its lift along the path `T(u,tr)`, `0 <= t <= 1`. So `X~ T~(u,r) X~^-1 = T~(Xu,r)` for every `X~ in G~` over `X`, and `T~(u,r)T~(u,r') = T~(u,r+r')`. Let `e, f` be the standard basis, and `x(r) = T~(e,-r)`, which lies over the matrix with the rows `(1,r)`, `(0,1)`.

**Part 1.** The proof in Section 1 of `bi-orderable-group-with-invisible-centre-proof` holds for `2 x 2` matrices of determinant 1 word for word.

**Part 2.** Let `N` be a normal subgroup of `E`, not contained in `<z>`.

*Step 1. There is an ideal `J != 0` in `I` with `x(l) in N` for all `l in J`.* Take `X~ in N` over `X != 1`, and let `X` have the rows `(a,b)`, `(c,d)`. Then `a, d in 1 + I` and `b, c in I`.

(i) Let `c != 0`. Put `u = 1 + sc`, a unit in `1 + I`, and `m = (u - u^-1)d/c = s(2 + sc)d/u in I`. The matrix `Y` with the rows `(u,m)`, `(0,u^-1)` is in `Q`. The vector `p = X^-1 e` has the coordinates `(d,-c)`, and `Yp = u^-1 p`. So `W = X Y X^-1 Y^-1` maps `e` to `u^-2 e`:

    e -> u^-1 e -> u^-1 p -> u^-2 p -> u^-2 e.

For a lift `Y~ in E` the element `W~ = [X~,Y~]` lies in `N`, and `W~ x(l) W~^-1 = x(u^-4 l)`, because `T(u^-2 e, r) = T(e, u^-4 r)`. So `N` contains `[W~,x(l)] = x((u^-4 - 1)l)` for all `l in I`. Here `u^4 != 1`, since `u != 1` and `u` is not `-1`. Take `J = (u^-4 - 1)I`.

(ii) Let `c = 0` and `a != 1`. In the same way `[X~,x(l)] = x((a^2 - 1)l) in N`, and `a^2 != 1`. Take `J = (a^2 - 1)I`.

(iii) Let `c = 0` and `a = 1`. Then `X~ = x(b)z^j` with `b != 0`. For `u in 1 + I` the diagonal matrix with the entries `u, u^-1` is in `Q`. Conjugation with a lift of it and division by `X~` give `x((u^2 - 1)b) in N`. For `u = 1 + i` and `u = 1 - i`, `i in I`, the difference of the two values of `u^2 - 1` is `4i`. So `x(4bi) in N` for all `i in I`. Take `J = 4bI`.

*Step 2. The same for other vectors.* Let `g in SL(2,Z)`, with a lift `g~ in G~`. As `g` normalizes `Q`, `g~` normalizes `E`. So `g~^-1 N g~` is a normal subgroup of `E`, not contained in `<z>`. By Step 1 it contains `T~(e,l)` for all `l` in some ideal `J_g != 0`. So `N` contains `T~(ge,l)` for these `l`. The vectors `f`, `e + f` and `e - f` are of the form `ge`. As `R` has no zero divisors, there is one ideal `J != 0` in `I` with

    T~(c,l) in N   for all l in J and c = e, f, e + f, e - f.

*Step 3.* This is (4) in Section 4 of `bi-orderable-group-with-invisible-centre-proof`, with `e = e_1`, `f = f_1`. From there on that section uses only these four vectors, the plane with the basis `e, f`, and units `1 - m l^2` of `R` with `l in J`. So it gives `z in N`.

**Part 3.** `Q` is a countable subgroup of `SL(2)` over the field of fractions of `R`. By Guentner, Higson and Weinberger it has the Haagerup property: there is a conditionally negative definite function `h_1 >= 0` on `Q` such that `h_1 <= C` holds only at finitely many elements, for every `C`. The Lie group `G~` has the Haagerup property: there is a continuous conditionally negative definite function `h_2 >= 0` on `G~` such that `h_2 <= C` holds only on a compact set, for every `C`. On `E` consider `h = h_1(image in Q) + h_2`. It is conditionally negative definite. If `h(y) <= C`, then the image of `y` in `Q` is one of finitely many elements, and `y` lies in a compact set. Over each element of `Q` there is a coset of `<z>`, a closed discrete subset of `G~`, which meets a compact set in finitely many points. So `h <= C` holds only at finitely many elements of `E`.

There is also a direct reference: by Y. de Cornulier, *Kazhdan and Haagerup properties in algebraic groups over local fields*, Theorem 1.14, quoted as Theorem 1.10 in [arXiv:1408.5238](https://arxiv.org/abs/1408.5238), a connected simple Lie group with the discrete topology has the Haagerup property exactly if it is locally isomorphic to `SO(3)`, `SL(2,`**R**`)` or `SL(2,`**C**`)`. So every countable subgroup of `G~` has it.

**Part 4.** Let `S` be a finite subset of `E`. An element of `S` lies over a matrix `X(s)` whose entries are quotients of polynomials in `s`. For a real number `t` near `s` the matrix `X(t)` is defined, and we move the given lift of `X(s)` continuously to a lift of `X(t)`, along the path between `s` and `t`. Call the result `m_t`. As `s` is transcendental, an equation between matrices over `R` is one between rational functions, so `X(t)Y(t) = (XY)(t)`. By uniqueness of lifts `m_t(xy) = m_t(x)m_t(y)` for `x, y, xy in S`, if `t` is so near to `s` that no denominator of the matrices of `S` vanishes between `s` and `t`. And `m_t` is one-to-one on `S`, if `t` is not a zero of one of finitely many functions, the entries that are not identically 0 of the differences `X(t) - Y(t)`; two different lifts of the same matrix stay different. Take for `t` a rational number with these properties. Then all `X(t)` have entries in `Z[1/N]` for some `N`, and `m_t` maps `S` into `L_N`. Soficity and hyperlinearity are properties of the finite pieces of the multiplication table. QED
