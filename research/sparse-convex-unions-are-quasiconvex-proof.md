---
rg: 2
id: sparse-convex-unions-are-quasiconvex-proof
kind: route
title: "A nearly shortest path that alternates between sides in the convex sets and short jumps is a local quasi-geodesic, by tree approximation"
target: sparse-convex-unions-are-quasiconvex
requires: []
---

## Tree approximation

**Fact T.** For `n ∈ N`, `δ ≥ 0` there is `c = c(n,δ) ≥ 1` such that: if `z_0,...,z_n` are points of a `δ`-hyperbolic geodesic space `X` and `s_i` is a geodesic from `z_{i-1}` to `z_i`, then there are a metric tree `T` and a map `f` from the disjoint union of the `s_i` to `T` that is affine on each `s_i` (it multiplies arc length by a constant depending on `i`), sends
the two copies of each `z_i` to one point, and satisfies `|d_T(f(x),f(y)) − d(x,y)| ≤ c` for all `x, y`.

*Proof.* By the tree approximation theorem (Ghys–de la Harpe, *Sur les groupes hyperboliques d'après Mikhael Gromov*, Ch. 2, Theorem 12) there are a tree `T` and a map `Φ` from the union of geodesics `[z_0,z_i]` to `T` with `|d_T(Φx,Φy) − d(x,y)| ≤ c_1(n,δ)`. Let `f` map `s_i` affinely onto the geodesic of `T` from `Φ(z_{i-1})` to `Φ(z_i)`. Let `x ∈ s_i`. By thinness of
triangles there is `x' ∈ [z_0,z_{i-1}] ∪ [z_0,z_i]` with `d(x,x') ≤ 4δ`. The distances of `Φ(x')` to the two ends of `f(s_i)` differ from those of `x` to the ends of `s_i` by at most `c_1 + 4δ`, and the length of `f(s_i)` differs from that of `s_i` by at most `c_1`. In a tree a point is determined up to a bounded error by such data, so `d_T(Φ(x'), f(x)) ≤ 5(c_1+4δ)`. Hence
`|d_T(f(x),f(y)) − d(x,y)| ≤ c_1 + 8δ + 10(c_1+4δ)`. ∎

**Fact L.** (Coornaert–Delzant–Papadopoulos, *Géométrie et théorie des groupes*, Ch. 3, Theorems 1.2 and 1.4.) For `C, δ ≥ 0` there are `L = L(C,δ)` and `K_1 = K_1(C,δ)` such that in a `δ`-hyperbolic geodesic space a path `β`, parametrised by arc length, with `length(β|[a,b]) ≤ d(β(a),β(b)) + C` for all subpaths of length at most `L`, has its endpoints joined only by geodesics that lie in
the `K_1`-neighbourhood of `β`.

## Constants

Let `n = 2m+1`, `c = c(n,δ)`, `J = c`, `D = 2c+2`, `C = n^2 D + (n+1)c`, `L = L(C,δ)`, `K_1 = K_1(C,δ)`. Put `r = L` and `K = K_1 + J`.

## The path

Let `x, y ∈ Z`. A *J-path* from `x` to `y` is a path of the form `[p_1,q_1][q_1,p_2][p_2,q_2]...[p_k,q_k]` with `p_1 = x`, `q_k = y`, where `[p_i,q_i]` is a geodesic contained in a member `Q_i` of `𝒬` (a *side*), and `[q_i,p_{i+1}]` is a geodesic of length at most `J` (a *jump*). Sides and jumps may be degenerate.

`J`-paths exist: `Z` is connected and is the union of a locally finite family of closed sets, so there is a finite chain of members of `𝒬` from one containing `x` to one containing `y`, consecutive ones intersecting (the union of all members that can be reached by chains from a given one is open and closed in `Z`).

Let `I` be the infimum of the lengths of all `J`-paths from `x` to `y`. Among the `J`-paths of length less than `I + 1` let `β` be one with the least number of sides. Then the sets `Q_1,...,Q_k` are pairwise different: if `Q_i = Q_j` with `i < j`, replace the part from `p_i` to `q_j` by a geodesic `[p_i,q_j] ⊂ Q_i`; the length does not increase and the number of sides drops.

**Claim.** If a subpath `β'` of `β` from `a` to `b` has length at most `L`, then `length(β') ≤ d(a,b) + C`.

*Proof.* `β'` lies in the closed ball of radius `L = r` around `a`. The sides that `β'` meets lie in different members of `𝒬`, all of which meet this ball, so there are at most `m` of them. So `β'` is a concatenation of at most `n = 2m+1` geodesic segments: at most `m` pieces of sides and at most `m+1` pieces of jumps. Adding degenerate segments, let `s_1,...,s_n` be these segments, `s_i` from `z_{i-1}` to
`z_i`, `z_0 = a`, `z_n = b`, and let `f` be as in Fact T, `σ_i = f(s_i)`. Then `Σ|σ_i| ≥ length(β') − nc` and `d_T(f(a),f(b)) ≤ d(a,b) + c`.

For all but finitely many points `t` of the finite tree spanned by the `σ_i` let `ν(t)` be the number of `i` with `t ∈ σ_i`. The `σ_i` form a path from `f(a)` to `f(b)` and each `σ_i` passes through `t` at most once. So `ν(t)` is odd if `t` lies on the geodesic `γ` from `f(a)` to `f(b)`, and even otherwise. Since `ν − 1 ≤ ν(ν−1)` for `ν ≥ 1` and `ν ≤ ν(ν−1)` for `ν ≥ 2`,

`Σ|σ_i| − |γ| = ∫ (ν − 1_γ) ≤ ∫ ν(ν−1) = 2 Σ_{i<j} |σ_i ∩ σ_j|.`

Suppose `length(β') > d(a,b) + C`. Then `2 Σ_{i<j}|σ_i ∩ σ_j| > C − (n+1)c = n^2 D`, so there are `i < j` such that the segment `σ_i ∩ σ_j` has length more than `D`. As `|σ_i|, |σ_j| > D > 2c = J + c`, neither `s_i` nor `s_j` is a piece of a jump. So `s_i ⊂ Q`, `s_j ⊂ Q'` for two members of `𝒬` (pieces of two different sides, since consecutive pieces of sides are separated by jumps).

Let `u` be the first point of `s_i`, in the direction of `β`, with `f(u) ∈ σ_i ∩ σ_j`, and let `v ∈ s_j` with `f(v) = f(u)`. Then `d(u,v) ≤ c = J`. The part of `s_i` after `u` contains a point `u'` such that `f(u), f(u')` are the ends of `σ_i ∩ σ_j`; so its length is at least `D − c`. Replace the part of `β` from `u` to `v` by the jump `[u,v]`. The result is a `J`-path (`u` cuts its side in `Q`, `v` cuts its side in
`Q'`; parts of geodesics in `Q`, `Q'` are again geodesics in `Q`, `Q'`), and it is shorter than `β` by at least `(D − c) − c = 2`. So its length is less than `I + 1 − 2 < I`, a contradiction. ∎

By the claim and Fact L every geodesic from `x` to `y` lies in the `K_1`-neighbourhood of `β`. Every point of `β` is within `J` of `Z`. So the geodesic lies in the `K`-neighbourhood of `Z`. ∎
