---
rg: 2
id: orbit-equivalence-price-is-zero-or-infinite-proof
kind: route
title: "Follow T inside long intervals of S, and pay only where T leaves them"
target: orbit-equivalence-price-is-zero-or-infinite
requires: []
---

Notation as on the page `orbit-equivalence-price-is-zero-or-infinite`. `S` and `T` have the same orbits, `Tx = S^(α(x)) x`, `Sx = T^(β(x)) x`, and `φ(|α|), φ(|β|)` are integrable. The way of joining runs in Section 2 is also used in the proof of `odometer-price-is-decided-by-names`.

## 1. Facts on φ

(F1) `φ(s+t) <= φ(s) + φ(t)`. (F2) `min(1, a/v) φ(Cv) <= C φ(a)` for `C >= 1`. (F3) `(b, s) -> b φ(s/b)` is concave and homogeneous; so sums and integrals of `b_i φ(s_i/b_i)` are at most `b φ(s/b)` with the sums or integrals `b, s` of the `b_i, s_i`. For `δ > 0` let `M(δ)` be the supremum of `∫_E φ(|β|) dμ` over all `E` with `μ(E) <= δ`; `M(δ) -> 0` for `δ -> 0`.

## 2. Proof of the theorem

**Intervals.** Let `v` be large. There is a set `F` such that every `S`-orbit returns to `F` after `2v` or `2v + 1` steps (Alpern). The *position* of `x` is the number of steps since the last visit to `F`. For `o ∈ [0, v)` cut all orbits of `S` before each point whose position is `o` or `o + v`. This divides the orbits into *`S`-intervals* `J` with at most `v + 1` points. Let `J(x)` be the interval of `x`, `J^+` the next interval after `J`, and

    L = { x : Tx not in J(x) },      B = { x : x is the last point of J(x) in the order of S }.

For a random `o` each cut is made with probability at most `1/v`. So `P(x ∈ L) <= min(1, |α(x)|/v)` and `P(x ∈ B) <= 1/v`. By (F2)

    E ∫_L ( 1 + φ(|α|) + φ(2v+2) ) dμ  <=  ∫ min(1, |α|/v) ( 1 + φ(|α|) + φ(2v+2) ) dμ  ->  0      (v -> ∞),

by dominated convergence: the integrand is at most `1 + 5 φ(|α|)`, and it tends to 0. Also

    E ∫_B ( φ(|β|) + 2 φ(v+1) ) dμ  <=  (1/v) ( ∫ φ(|β|) dμ + 2 φ(v+1) )  ->  0.

So for large `v` we can fix an `o` for which both integrals are as small as we like. In particular `μ(L)` is small.

**A new order in each interval.** Draw an arrow from `x` to `Tx` for each `x ∉ L`. In an interval `J` the arrows form disjoint pieces of an orbit of `T`, the *runs*; there are no cycles, since `T` has no periodic points. Each run ends in a point of `L`, so `J` has `k_J = |J ∩ L| >= 1` runs. The pairs `(x, Sx)` with `x, Sx ∈ J` connect all points of `J`. So we can choose `k_J - 1` of them, the *bridges*, which together with the arrows form a tree on `J`. Walk once around this tree, starting anywhere and using every edge twice. Order the runs by the time at which the walk first meets their starting points, and let every run be passed from its start to its end. This is the *new order* of `J`. (All choices can be made measurably, since the intervals are finite.)

Let `ρ` map the `k`-th point of `J` in the order of `S` to the `k`-th point in the new order, for all `J`. Then `S' = ρSρ^(-1)` sends each point of `J` to the next one in the new order, and the last one to the first one of `J^+`. So `S'x = Tx` for all `x ∉ L`.

**The cocycle of `T` with respect to `S'`.** Let `x ∈ L`. As `ρ(J) = J` for all `J`, the distance of `x` and `Tx` along `S'` is at most `|α(x)| + 2v + 2`. So the integral of `φ` of this distance over `L` is at most `∫_L (φ(|α|) + φ(2v+2)) dμ`, which is small.

**The cocycle of `S'` with respect to `T`.** Let `x ∈ L`. An arrow is a step of length 1 along `T`, a bridge `(y, Sy)` a step of length `|β(y)|`.

*(a) `x` is not the last point of `J` in the new order.* Then `x` is the end of a run, and `S'x` is the start of the next run. Go back along the run of `x` to its start, and then along the walk to the start of the next run. For all these `x` in `J` together every arrow is used at most `1 + 2` times and every bridge at most twice. By (F1) and (F3) the sum of `φ(distance)` over these `x` is at most `k_J φ(3|J|/k_J) + 2 · (sum of φ(|β|) over the bridges of J)`. Integrated over all intervals, by (F3), this is at most

    μ(L) φ( 3/μ(L) ) + 2 M(μ(L)),

since the bridges start in a set of measure at most `μ(L)`. It is small, because `φ(t)/t -> 0`.

*(b) `x` is the last point of `J` in the new order.* Go in the tree of `J` to the last point `y` of `J` in the order of `S`, then to `Sy`, then in the tree of `J^+` to the first point in the new order. No edge is used twice in one tree. So `φ(distance) <= 2 φ(v+1) + φ(|β(y)|) +` the sum of `φ(|β|)` over the bridges of `J` and `J^+`. Integrated, this is at most `∫_B (φ(|β|) + 2φ(v+1)) dμ + 2 M(μ(L))`, which is small.

With the term `μ(L)` for the 1 in the cost, `cost_φ(S', T)` is as small as we like. ∎

## 3. Example: entropy

**Corollary** (a case of a theorem of D. Kerr and H. Li). *Let `φ ∈ Φ` and `log(1+t) <= A φ(t) + A`. If `S` and `T` are `φ`-integrably orbit equivalent, then `h(S) = h(T)`.*

*Proof.* By symmetry `h(T) <= h(S)` is enough; let `h(S) < ∞`. Let `P` be a finite partition and `ε > 0`. Take `S'` with `cost_φ(S', T) < ε`, with the cocycles `α', β'`. Since `h(S', P) <= h(S)`, for large `N` all but the fraction `ε` of the `P`-names of length `N` or `N + 1` along `S'` belong to a set of at most `e^(N(h(S) + ε))` names. Divide the orbits of `S'` into tiles `V` of length `N` or `N + 1` (Alpern), so that nothing is left over; for a suitable choice the tiles with other names have together measure at most `3ε`.

Let `I = {x, Tx, ..., T^(n-1) x}`, let `V_1, ..., V_g` be the tiles contained in `I`, in the order of `S'`, and let `θ` be the bijection from `I` to `[0, n)` that puts these tiles one after the other, and then the other points of `I` in their order along `T`. Let `Y` be the set of the points of `I` whose tile, or the next tile, is not contained in `I`. The diameter `D` along `T` of a tile together with the next one satisfies `∫ φ(D) dμ <= (2N + 2) ∫ φ(|β'|) dμ < ∞`. If `T^i x ∈ Y`, then `D(T^i x) >= min(i+1, n-i)`. So the mean of `|Y|` is at most `2 ∫ min(D, n) dμ`. As `min(D,n) φ(n)/n <= φ(D)`, dominated convergence gives `mean|Y| · (1 + φ(n))/n -> 0`, and hence `mean|Y| · log n = o(n)`.

The `P`-name of `I` is determined by `θ`, by the lengths and the names of the tiles, and by the names of the points outside of the tiles. *Lengths and names of the tiles:* there are at most `n/N` tiles; those with untypical names contain in the mean at most `3εn` points. *Points outside of the tiles:* they are in `Y`. *`θ`:* it is determined by `θ(x)`, by its breaks, that is the `y` with `θ(Ty) != θ(y) + 1`, and by the signed jumps there. If neither `y` nor `Ty` is in `Y`, then a break is possible only for `y` with `S'y != Ty`, and the jump is at most `|α'(y)|`, since leaving out tiles makes distances along `S'` smaller. For the other breaks the jump is at most `n`. So the mean of the sum of `1 + log(1 + |jump|)` over all breaks is at most `(1 + 2A) ε n + o(n)`. The places of the breaks and the choice of the untypical tiles are subsets whose density tends to 0 with `ε` (the second one for large `N`), so they give only a factor `e^(o(1) n)`. The number of sequences of `b` integers `d` with `Σ log(1+|d|) <= E` is at most `e^(2E) (Σ_d (1+|d|)^(-2))^b`.

So for large `n` all `x` outside of a set whose measure tends to 0 with `ε` have one of at most `e^(n(h(S) + o(1)))` names, where `o(1)` tends to 0 with `ε`. Hence `h(T, P) <= h(S)`. ∎
