---
rg: 2
id: micro-supported-groups-have-unbounded-exponent-proof
kind: route
title: An element that moves a small set around, times an element supported in that set, has larger order
target: micro-supported-groups-have-unbounded-exponent
requires: []
---
We show by induction on k: *for every nonempty open V there is an element supported in V, that is, trivial outside V, of order at least 2ᵏ or infinite.* For k = 0 any nontrivial element supported in V will do.

Let k ≥ 0, and let V be nonempty and open. Let x ≠ 1 be an element supported in V. We may assume that x has finite order m. The orbits of ⟨x⟩ have at most m points. For each j the set of points whose orbit has at least j points is open, because X is Hausdorff: the first j points p, xp, …, x^{j−1}p of such an orbit are different and stay different for points near p. Let s be the largest size of an orbit, and let p be a point with an orbit of s points. Then s ≥ 2, and there is an open neighbourhood U of p such that U, xU, …, x^{s−1}U are disjoint and every point of U has an orbit of exactly s points. So xˢ is the identity on U. Since x moves p, p lies in V. Since x is trivial outside V, it maps V onto V. So we may shrink U such that U ⊂ V.

By induction there is an element y supported in U of order r ≥ 2ᵏ or infinite. Put g = yx. It is supported in V. For u in U and 1 ≤ j < s the point x^ju lies outside U, so y fixes it. Hence gʲu = x^ju for 1 ≤ j < s, and gˢu = yxˢu = yu. So g maps U to xU, …, and gˢ acts on U as y. If gⁿ = 1 with n ≥ 1, then s divides n, since gⁿU = x^{n'}U with n' the remainder of n modulo s, and this is disjoint from U unless n' = 0. And then y^{n/s} is trivial on U, hence trivial. So y has finite order r, r divides n/s, and n ≥ rs ≥ 2ᵏ⁺¹. Hence g has order at least 2ᵏ⁺¹ or infinite order. ∎
