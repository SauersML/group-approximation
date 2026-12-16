---
rg: 2
id: amenable-kernels-keep-tree-defect-zero-proof
kind: route
title: Trees on the orbits of the amenable kernel, and for every generator one bridge per large finite piece, make all lifted words commute with the trees up to a small error
target: amenable-kernels-keep-tree-defect-zero
requires:
  - broken-2-cells-at-least-second-l2-betti-number
---

Words are read from right to left. `F = F(S)`; a word `u` acts on a `G`-space through `q(u)`. A rerouting is given by any Borel functions `p_s : X -> F` with `q(p_s(x)) = s`, and `a(s, x) = p_s(x)`. All statements about points hold outside null sets. Write `err_a(w) = mu{x : a(w, x) is not 1}`.

## 0. Preparations

*The alphabet.* Let `S'` be another alphabet for `G`. Choose homomorphisms `j : F(S) -> F(S')` and `i : F(S') -> F(S)` over `G`. If `a` is a rerouting for `S`, then `a'(s', x) = j(a(i(s'), x))` is one for `S'`, and `err_(a')(w) <= err_a(i(w))`. So defect zero does not depend on the alphabet. If `P` is a finite
presentation, every element of `ker q` is a product of conjugates of relators, so defect zero is the same as `td(P) = 0`.

*Subgroups.* Let `H` be a subgroup of `G` and `L = q^(-1)(H)`, a free group that maps onto `H` with kernel `ker q`. Let `a` be a rerouting for `G`. If `u` is in `L`, then `q(a(u, x)) = q(u)`, so `a(u, x)` is in `L`. So the restriction of `a` to `L` is a rerouting for `H`, with a basis of `L` as alphabet and with the same errors.

*Coinduction.* Let `H` be a subgroup of `G` and `Z` a probability-measure-preserving `H`-space. The coinduced `G`-space `X` has a measure-preserving map `rho : X -> Z` with `rho(hx) = h rho(x)` for `h` in `H`.

*Unions.* Let `G` be the union of an increasing sequence of subgroups `G_i` with defect zero, and `W` a finite subset of `ker q`. The letters `S_0` in `W` are finitely many, so their images lie in some `G_i`. Let `b` be a rerouting for `G_i` over `Z`, with an alphabet that contains `S_0` and is mapped to `F` over `G`, as in the first step. On the product of the coinduced space
and a free action of `G` put `p_s(x) = b(s, rho(x))` for `s` in `S_0` and `p_s(x) = s` for the others. The errors on `W` are those of `b`.

## 1. Amenable kernel

Let `N` be amenable and normal, `Q = G/N`, and `qq : F -> Q`. We use the same alphabet `S` for `G` and `Q`. Let `W` be a finite subset of `ker q` and `e > 0`. As `ker q` lies in `ker qq`, there is a rerouting `A` for `Q` over a free action of `Q` on `Y` with `err_A(w) < e` for `w` in `W`. Let `X = Y x Z`, where `Z` is a free action of `G`
and `G` acts on `Y` through `Q`. Write `y(x)` for the first coordinate of `x`.

*Trees on the orbits of N.* By Ornstein and Weiss the orbit relation of `N` on `X` is the union of an increasing sequence of relations `E_1, E_2, ...` with finite classes. So it has a treeing. Give each edge of the treeing, in one direction, a word in `F` that leads from one end to the other, and the inverse word in the other direction. For `z` in `Nx` let
`t(z, x)` in `F` be the product of the words along the path from `x` to `z`. So

    (1)  t(z', z) t(z, x) = t(z', x),   q(t(nx, x)) = n.

*One bridge per piece.* Fix `k`, and let `b(x)` be a Borel choice of a point in the `E_k`-class of `x`, the same for all points of the class. For `s` in `S` let

    B(s, x) = t(sx, s b(x)) . s . t(b(x), x).

As `N` is normal, `s b(x)` and `sx` are in one `N`-orbit. So `q(B(s, x)) = s`, and this defines a rerouting `B` for `G`, which depends on `k`.

**Lemma 1.** For all `u` in `F` and `n` in `N` the measure of the set of `x` with

    (2)  B(u, nx) t(nx, x) = t(unx, ux) B(u, x)

tends to 1 for `k` to infinity.

*Proof.* Let `u = s` be a letter, and let `nx` and `x` be in one `E_k`-class; the measure of these `x` tends to 1. Then `b(nx) = b(x) = b`, and by (1) both sides of (2) are `t(snx, sb) s t(b, x)`. Let `u = s^(-1)`. As `B(s^(-1), x)` is the inverse of `B(s, s^(-1) x)`, (2) for `s^(-1)`, `n`, `x` is the same as (2) for `s`, `s^(-1) n s`, `s^(-1) x`. If
(2) holds for `u'`, `n`, `x` and for `v`, `u' n u'^(-1)`, `u' x`, then it holds for `v u'`, `n`, `x`, because `B` is a cocycle. All maps here preserve the measure. QED

*The rerouting for G.* The words `A(s, y(x))` and `s` have the same image in `Q`, so `A(s, y(x)) x` and `sx` are in one `N`-orbit. Let

    p_s(x) = t(sx, A(s, y(x)) x) . B(A(s, y(x)), x).

Then `q(p_s(x)) = s`. Let `a` be the cocycle with these values.

**Lemma 2.** For every `u` in `F` the measure of the set of `x` with

    (3)  a(u, x) = t(ux, A(u, y(x)) x) . B(A(u, y(x)), x)

tends to 1 for `k` to infinity.

*Proof.* For a letter it is the definition. Let `u = s^(-1)`, `z = s^(-1) x`, `c = A(s, y(z))` and `v = c^(-1) = A(s^(-1), y(x))`. Then `a(s^(-1), x)` is the inverse of `t(x, cz) B(c, z)`, which is `B(v, cz) t(cz, x)`. If (2) holds for `v`, the element `n` with `cz = nx`, and `x`, this is `t(z, vx) B(v, x)`, as in (3). Here `v` and `n` depend on
`x`, but take countably many values that do not depend on `k`. So up to a set of small measure there are finitely many, and Lemma 1 applies.

Let (3) hold for `u'` at `x` and for a letter or inverse letter `v'` at `u'x`. Let `c = A(u', y(x))`, `z = cx`, `v = A(v', y(u'x))`, and `u'x = nz` with `n` in `N`. Then

    a(v' u', x) = t(v' u' x, v n z) B(v, nz) t(nz, z) B(c, x).

If (2) holds for `v`, `n`, `z`, this is `t(v'u'x, vz) B(v, z) B(c, x) = t(v'u'x, vcx) B(vc, x)`, and `vc = A(v'u', y(x))`. Again `v`, `c`, `n` take countably many values that do not depend on `k`, and for fixed `c` the map from `x` to `z` preserves the measure. QED

*End.* Let `w` be in `W`. Outside a set of measure less than `e` we have `A(w, y(x)) = 1`. If (3) holds as well, then `a(w, x) = t(wx, x) B(1, x) = 1`, because `wx = x`. So for large `k` all `err_a(w)` are less than `2e`. This proves statement 1.

## 2. Amenable quotient

Let `N` have defect zero and let `C = G/N` be amenable. Let `L = q^(-1)(N)`, with a basis as alphabet for `N`. Let `W` be a finite subset of `ker q` and `e > 0`.

Let `Y` be a free action of `C`, and let its orbit relation be the union of the increasing sequence of finite relations `E_k`. Choose `k` such that for all `w` in `W`, outside a set of measure less than `e`, all points on the path of `w` from `y` are in one `E_k`-class. Let `b(y)` be a chosen point of the class of `y`, and `c(y)` a word in `F` with
`c(y) y = b(y)`, chosen in a Borel way. There is a finite set `K` of words that contains `c(y)` outside a set of measure less than `e`.

The words `c w c^(-1)` with `c` in `K` and `w` in `W` are in `ker q`. So there is a rerouting `d` for `N`, a cocycle `L x Z -> L` over a free action of `N` on `Z`, with `err_d(c w c^(-1)) < e/|K|` for all of them. Let `X` be the product of `Y` and the space coinduced from `Z`, with `rho` as in Section 0. The action of `G` on `X` is free: an element with a fixed point
is in `N` because of `Y`, and then trivial because of `Z`.

Let `x` have first coordinate `y`. If `sy` is in the `E_k`-class of `y`, then `l = c(sy) s c(y)^(-1)` fixes `b(y)`, so its image in `C` is trivial, and `l` is in `L`. Put

    p_s(x) = c(sy)^(-1) d(l, rho(c(y) x)) c(y),

and `p_s(x) = s` otherwise. Then `q(p_s(x)) = s`. Let `w = s_m ... s_1` be in `W`, with letters or inverse letters, and let all points `y_0 = y, y_1, ..., y_m = y` on its path be in one class. Let `x_i` be the points on the path from `x`, `z_i = c(y_i) x_i` and `l_i = c(y_i) s_i c(y_(i-1))^(-1)`. Then `z_i = l_i z_(i-1)`, so `rho(z_i) = l_i rho(z_(i-1))`, and
all inner factors cancel:

    a(w, x) = c(y)^(-1) d(l_m ... l_1, rho(z_0)) c(y),   l_m ... l_1 = c(y) w c(y)^(-1).

So for `c(y) = c` in `K` this is 1 unless `rho(cx)` is in the set where `d(c w c^(-1), .)` is not 1. This set has measure less than `e/|K|`. So `err_a(w) < 3e`. This proves statement 2.

## 3. Consequences

*Groups with defect zero are sofic.* For finitely presented groups this is Son's Proposition 3.2 (arXiv:2610.02213v3), and its proof works here. A group is sofic if its finitely generated subgroups are, and defect zero passes to subgroups (Section 0). So let `G` be finitely generated and `S` finite. Let `W` be a finite subset of `F` and `e > 0`. Take a rerouting `a` with `err_a(w) < e` for all `w` in `W` that lie in `ker q`. For the other `w` in `W`, `a(w, x)` is never 1, because `q(a(w, x)) = q(w)`. By Son's Lemma 3.1,
whose proof uses no relators, there is a homomorphism from `F` to a finite symmetric group for which the share of fixed points of each `w` in `W` is as close as we like to `mu{x : a(w, x) = 1}`. So it is almost 1 for `w` in `ker q` and almost 0 otherwise.

*Quotients.* One-relator groups have defect zero (Proposition 3(4) of `broken-2-cells-at-least-second-l2-betti-number`, from Son; with infinitely many generators by the statement on unions). The group `SL_2(Z)` is virtually free, so it is treeable and has defect zero. So statement 1 applies to its semidirect product with `Z^2`.

*The groups of Kun and Thom.* Their group is the semidirect product of a direct sum of groups of order two with a residually finite group `Q`. The kernel is abelian and the group is not sofic, so by statement 1 `Q` does not have defect zero. QED
