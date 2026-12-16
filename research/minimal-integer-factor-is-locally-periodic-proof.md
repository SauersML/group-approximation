---
rg: 2
id: minimal-integer-factor-is-locally-periodic-proof
kind: route
title: "Close up tall Rokhlin towers over a base so small that the elements do not vary near it"
target: minimal-integer-factor-is-locally-periodic
requires: []
---

Let `g` be in `[[H x (Z x X)]]`. For `x` in `X` put `g^x = { (k,n) in H x Z : (k,(n,x)) in g }`. Since `g` is compact and open, it is a finite disjoint union of sets `E x {n} x U` with `E` a compact open bisection of `H` and `U` clopen in `X`. So there is `N` with `|n| <= N` on `g`, and `g^x` takes finitely many values and is locally constant in `x`. The product is

    (1)   (g g')^x = { (k k', n + n') : (k',n') in g'^x, (k,n) in g^{T^{n'} x} },

where `k k'` is defined.

**Towers.** Let `F` be a finite subset of the group. We may assume that `F` contains 1 and all inverses of its elements. The *enlarged set* consists of all products of two elements of `F`. Let `N` be a bound as above for all these elements. Choose a nonempty clopen `B` in `X` so small that
- for `|b| <= N` and every `g` in the enlarged set, `g^x` is constant for `x` in `T^b B`, with value `g^(b)`,
- the first return time to `B` is larger than `2N` everywhere. This is possible because `T` has no periodic points.

By minimality the return time is bounded. Cut `B` into clopen sets `B_1, ..., B_m` such that on `B_i` the return time is a constant `h_i` and, for `0 <= b < h_i` and all `g` in the enlarged set, `g^x` is constant for `x` in `T^b B_i`, with value `g^(i,b)`. The sets `T^b B_i`, `0 <= b < h_i`, partition `X`. We extend `g^(i,b)` to all integers `b` with period `h_i`.

**The key point.** Recall that `h_i > 2N`. For `|b| <= N`, `g^(i,b) = g^(b)`. For `b >= 0` this is clear. For `b < 0`, `g^(i,b)` is the value on `T^{h_i+b} B_i`, which is contained in `T^b B` because `T^{h_i} B_i` is in `B`.

Consequently, if `x` is in `T^b B_i` with `0 <= b < h_i` and `|n'| <= N`, then

    (2)   g^{T^{n'} x} = g^(i, b+n').

This is clear if `0 <= b + n' < h_i`. If `b + n' >= h_i`, then `T^{n'}x` is in `T^{b+n'-h_i} B` and `0 <= b+n'-h_i < N`. If `b + n' < 0`, then `T^{n'}x` is in `T^{b+n'} B` and `-N <= b+n'`. In both cases the key point gives (2).

**The model.** Identify the units of `R_{h_i}` with `Z/h_i`. For `g` in the enlarged set let `f_i(g)` be the set of all `(k, (b+n, b))` with `b` in `Z/h_i` and `(k,n)` in `g^(i,b)`, where `(b+n,b)` is the element of `R_{h_i}` from `b` to `b+n`. This is a compact open subset of `H x R_{h_i}`. By (1) and (2), `f_i(gg') = f_i(g) f_i(g')` for `g, g'` in `F`, as products of subsets of a groupoid.
Clearly `f_i(1)` is the unit space. So `f_i(g) f_i(g^{-1})` and `f_i(g^{-1}) f_i(g)` are the unit space for `g` in `F`. It follows that `f_i(g)` is a bisection with full source and range: *Let `P P' = P' P` be the unit space `E`. For `p` in `P` with range `u` there are `p_1` in `P`, `p'` in `P'` with `p_1 p' = u`, so `p'` has source `u`, `p' p` is defined and lies in `P'P`, so it is a unit and `p' = p^{-1}`.
If `p_2` in `P` has the same source as `p`, then `p_2 p'` is defined and lies in `PP'`, so it is a unit and `p_2 = p`. The same holds for ranges. Every unit is the range and the source of an element of `P`.*

**Injectivity.** Suppose `f_i(g) = 1` for all `i`, with `g` in the enlarged set. Then every `(k,n)` in every `g^(i,b)` has `k` a unit and `n = 0` modulo `h_i`. Since `|n| <= N < h_i`, `n = 0`. So `g = 1`. Now let `g, g'` be in `F` with `f_i(g) = f_i(g')` for all `i`. Then `f_i(g^{-1}g') = f_i(g^{-1}) f_i(g') = f_i(g)^{-1} f_i(g) = 1` for all `i`, so `g = g'`.

So `f = (f_1, ..., f_m)`, extended arbitrarily to the rest of the group, has the required properties, with values in the product of the groups `[[H x R_{h_i}]]`. QED
