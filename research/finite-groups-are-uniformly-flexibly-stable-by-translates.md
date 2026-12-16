---
rg: 2
id: finite-groups-are-uniformly-flexibly-stable-by-translates
kind: route
title: Send v to the function k -> f(k)v, let G translate these functions, and identify two of them when they agree on more than half of the group, without groupoids or coset spaces
target: finite-groups-are-uniformly-flexibly-stable
requires: []
---

This is a second proof of the target. It is about as long as `finite-groups-are-uniformly-flexibly-stable-proof`, but it uses fewer notions, and its constants are smaller. It may be easier to formalize; nobody has tried. The theorem is due to Becker and Chapman, https://arxiv.org/abs/2005.06652.

## What is proved

**Setting.** `V` is a finite nonempty set, and `d(p,q)` is the proportion of points of `V` at which two permutations `p,q` of `V` differ. `G` is a finite group and `m` is the uniform probability measure on `G`. (The proof only uses that `m` is a finitely additive probability measure on all subsets of `G` that is invariant under left and right translations. Every amenable discrete group has one, see Section 2.1 of Becker and Chapman, so (S) holds for all of these.) Let `f : G -> Sym(V)` be any map. Put

`delta(g) = integral of d( f(kg), f(k)f(g) ) dm(k)`, `delta = integral of delta(g) dm(g)`.

**(S)** There are a finite set `V'` containing `V` with `|V'| <= (1 + 28 delta)|V|` and an action `t : G -> Sym(V')` such that for every `g` in `G`

`#{ v in V : t(g)v != f(g)v } + |V' \ V| <= (108 delta + 2 delta(g)) |V|`.

**The target follows.** Let `D_max` be the maximum of `d(f(ab), f(a)f(b))`, which is called `D` in the target. The sets called `X` and `Y` in the target are `V` and `V'`, and `h` is `t`. (In Sections 2 and 3 below, `Y` is a different set.) Then `delta(g) <= D_max` for every `g`, and `delta <= D_max`. So `|V'| <= (1 + 28 D_max)|V|`, and the sum in the target is at most `110 D_max |V| <= 110 D_max |V'|`. The target asks for 546 and 1367.

Integrals of bounded functions against `m` are linear, monotone and invariant under left and right translations, and they commute with finite sums.

## 0. Functions on G

`G` acts on the set of all functions `F : G -> V` by `(gF)(x) = F(xg)`. This is a left action: `(k(gF))(x) = (gF)(xk) = F(xkg) = ((kg)F)(x)`. Put

`D(F,F') = m{ x : F(x) != F'(x) }`.

`D` satisfies the triangle inequality, and `D(gF,gF') = D(F,F')` because `m` is invariant under right translations.

For `v` in `V` let `i(v)` be the function `x -> f(x)v`. If `v != w`, then `f(x)v != f(x)w` for every `x`, so

**(0.1)** `D(i(v), i(w)) = 1` for `v != w`.

For `g` in `G` and `v` in `V` put

`c(g,v) = D( g i(v), i(f(g)v) ) = m{ x : f(xg)v != f(x)f(g)v }`.

Summing over `v` gives

**(0.2)** `sum_v c(g,v) = delta(g)|V|` for every `g`, and `sum_v integral of c(g,v) dm(g) = delta |V|`.

## 1. Good points

Call `v` *good* if `m{ g : c(g,v) >= 1/4 } < 1/3`. Let `V_0` be the set of good points. If `v` is not good, then the integral of `c(g,v)` over `g` is at least `(1/4)(1/3) = 1/12`. So by (0.2)

**(1.1)** `|V \ V_0| <= 12 delta |V|`.

Let `Omega = G x V_0`, with the action `k(g,v) = (kg,v)`, and for `p = (g,v)` in `Omega` let `F_p = g i(v)`. Then `F_(kp) = k F_p`.

**(1.2)** *For any three points `p_1, p_2, p_3` of `Omega`, not necessarily different, there are `k` in `G` and `w_1, w_2, w_3` in `V` such that for all `a, b`: `D(F_(p_a), F_(p_b)) < 1/2` if `w_a = w_b`, and `D(F_(p_a), F_(p_b)) > 1/2` if `w_a != w_b`.*

Let `p_a = (g_a, v_a)`. The set of `k` with `c(k g_a, v_a) >= 1/4` is a right translate of the set in the definition of a good point, so its measure is less than `1/3`, because `m` is invariant under right translations. Three such sets do not cover `G`. Take `k` outside all three and `w_a = f(k g_a) v_a`. Then `D(k F_(p_a), i(w_a)) = c(k g_a, v_a) < 1/4`. If `w_a = w_b`, then `D(k F_(p_a), k F_(p_b)) < 1/2`. If `w_a != w_b`, then by (0.1) it is greater than `1 - 1/4 - 1/4 = 1/2`. Finally `D(k F_(p_a), k F_(p_b)) = D(F_(p_a), F_(p_b))`.

## 2. The finite set with an action

For `p, q` in `Omega` write `p ~ q` if `D(F_p, F_q) < 1/2`. This is reflexive and symmetric. By (1.2) it is transitive: if `p_1 ~ p_2` and `p_2 ~ p_3`, then `w_1 = w_2 = w_3`. It is invariant under `G`, because `D(F_(kp), F_(kq)) = D(F_p, F_q)`. So `G` acts on the set of classes.

For `v` in `V_0` let `j(v)` be the class of `(1,v)`. As `F_(1,v) = i(v)`, (0.1) shows that `j` is injective.

For a class `y` put `N(y) = sum over u in V_0 of m{ g : (g,u) in y }`. As `m` is invariant under left translations, `N(ky) = N(y)`. For finitely many different classes `y` the numbers `N(y)` add up to at most `|V_0|`.

**(2.1)** `sum over v in V_0 of (1 - N(j(v))) <= 14 delta |V|`.

Let `v` be in `V_0`. For each `g` there is exactly one `u` in `V` with `f(g)u = v`, so `sum over u in V of m{ g : f(g)u = v } = 1`. If `u` is in `V_0`, `f(g)u = v` and `c(g,u) < 1/2`, then `D(F_(g,u), F_(1,v)) = D(g i(u), i(f(g)u)) = c(g,u) < 1/2`, so `(g,u)` lies in `j(v)`. Therefore `1 - N(j(v))` is at most the sum over `u` in `V` of `m{ g : f(g)u = v, and u is not in V_0 or c(g,u) >= 1/2 }`. Summing over `v` in `V_0` gives at most

`|V \ V_0| + sum_u m{ g : c(g,u) >= 1/2 } <= 12 delta |V| + 2 sum_u integral of c(g,u) dm(g) = 14 delta |V|`.

Let `Y` be the set of classes `y` with `N(y) > 1/2`. It is invariant under `G`, and it is finite, since it has at most `2|V_0|` elements. Let `V_1` be the set of `v` in `V_0` with `j(v)` in `Y`.

**(2.2)** `|V \ V_1| <= 40 delta |V|`, and at most `28 delta |V|` elements of `Y` are not in `j(V_1)`.

First, (2.1) holds with the sum taken over any subset of `V_0`, because the bound used for each `v` is not negative. Every `v` in `V_0 \ V_1` has `1 - N(j(v)) >= 1/2`, so `|V_0 \ V_1| <= 28 delta |V|`; now use (1.1). Second, let `y_1, ..., y_r` be different elements of `Y` outside `j(V_1)`. They are also outside `j(V_0)`, by the definition of `V_1`. So

`r/2 <= N(y_1) + ... + N(y_r) <= |V_0| - sum over v in V_0 of N(j(v)) <= 14 delta |V|`.

## 3. The action on V'

Let `V' = V ∪ (Y \ j(V_1))`, a disjoint union. By (2.2), `|V'| <= (1 + 28 delta)|V|`. The map that sends `j(v)` to `v` for `v` in `V_1` and fixes all other elements is a bijection from the disjoint union of `Y` and `V \ V_1` to `V'`. Let `G` act on `Y` as in Section 2 and trivially on `V \ V_1`, and let `t` be the action on `V'` that corresponds to this under the bijection.

Let `g` be in `G`. Suppose that `v` is in `V_1`, that `f(g)v` is in `V_1`, and that `c(g,v) < 1/2`. Then `g j(v)` is the class of `(g,v)`, and `D(F_(g,v), F_(1,f(g)v)) = c(g,v) < 1/2`, so `g j(v) = j(f(g)v)`, that is, `t(g)v = f(g)v`. So the points of `V'` that are not in `V`, together with the points `v` of `V` with `t(g)v != f(g)v`, are among

- the points of `Y \ j(V_1)`: at most `28 delta |V|`;
- the points of `V \ V_1`: at most `40 delta |V|`;
- the points `v` with `f(g)v` not in `V_1`: at most `40 delta |V|`, as `f(g)` is a permutation;
- the points `v` with `c(g,v) >= 1/2`: at most `2 delta(g) |V|`, by (0.2).

The sum is `(108 delta + 2 delta(g))|V|`. QED

## Comparison with the other proof and with the source

- The vote is the same. For a map `f` that respects the identity and inverses, `1 - c(g,v)` is the weight that Becker and Chapman give to the edge from `v` to `f(g)v`. The choice of one element outside three translates in (1.2) and the discarding of small parts are also theirs.
- Different here: `f` need not first be made to respect the identity and inverses, which costs the factor 7 in the other proof. There is no partial action and no groupoid, because `G` acts on the functions from the start. The completion to coset spaces is made in one step: each orbit of classes is a coset space. The composition property of the edges is here the transitivity of `~`. As `(g,v) ~ (1,w)` does not ask that `w = f(g)v`, the wider definition of the edges, by which the other proof repairs Proposition 2.15 of the source, comes by itself.
- Constants, for the distance and for the added points: the other proof 1367 and 546 for any `f`, and 195 and 78 if `f` respects the identity and inverses. Becker and Chapman 2039 and 1218 for a uniform defect, 2913 and 1740 for an average one, and 291 and 174 in both cases if `f` respects the identity and inverses (their Theorem 2.3). Here 110 and 28 in all cases. The distance of Becker and Chapman is divided by `|V'|`, the one here by `|V|`, so the bounds here are for the larger quantity. They are not optimized.
- Two web searches on 2026-12-15 found no proof other than that of Becker and Chapman. This is not a priority claim.
- `f(1)` need not be the identity, and `f(g^(-1))` need not be the inverse of `f(g)`.
