---
rg: 2
id: epidemic-coin-flips-have-few-bottlenecks-proof
kind: route
title: "One event changes the largest flow with capacity m by at most m; so its variance is small compared with the growth of its mean, and a coin flip leaves room only for a flow of order m"
target: epidemic-coin-flips-have-few-bottlenecks
requires: []
---

# Proof

## 0. The picture

Use the graphical construction on `[-T,0]`. There are three kinds of *events*, given by independent Poisson processes: an arrow from `y` to `x` at rate `θ w_(yx)`, a recovery mark at `x` at rate `μ_x`, and an outside mark at `x` at rate `ε`. Almost surely there are finitely many events, at different times.

The events *at* `x` are the arrows into `x`, the arrows out of `x`, and the recovery and outside marks at `x`. They cut the line `{x} × [-T,0]` into finitely many open intervals, the *pieces* of `x`. A *point* is always a point `(x,t)` inside a piece, so a point at which nothing happens.

An infection path is a finite sequence of pieces. It starts with a piece that begins at an outside mark. From a piece of `x` that ends at time `t` it goes on in one of two ways: to the next piece of `x`, if there is no recovery mark at `(x,t)`; or, if there is an arrow from `x` to `v` at time `t`, to the piece of `v` that begins at time `t`. It ends with the last piece of some vertex `v`; we say that it ends at `v`. A vertex `v` is infected at time 0 exactly if some infection path ends at `v`. A path contains all points of its pieces and no other points.

A family of infection paths is *admissible* if the paths end at different vertices and every point lies on at most `m` of them. `K_m` is the largest size of an admissible family, `η = m/n`, `F_η = K_m/n`.

For `m = n` the second condition is empty, so `K_n` is the number of infected vertices and `F_1 = S`. Always `F_η ≤ S`.

## 1. One event changes `K_m` by at most `m`

- *One more arrow, from `y` to `x` at time `t`.* Every old admissible family stays admissible. In a new one at most `m` paths use the arrow, since they all contain the points `(y,s)` just before time `t`. Without them an old admissible family remains. So `K_m` grows by at least 0 and at most `m`.
- *One more outside mark at `(x,t)`.* The same, since all paths that start there contain the points `(x,s)` just after time `t`.
- *One more recovery mark at `(x,t)`.* Every new admissible family is an old one. In an old one at most `m` paths cross the time `t` on the line of `x`, and the others stay infection paths. So `K_m` falls by at least 0 and at most `m`.

Write `D_z K` for the change of `K_m` when the event `z` is added. Then `|D_z K| ≤ m`, with a sign that depends only on the kind of `z`.

## 2. The variance

Let `λ` be the intensity measure of all events. The Poincaré inequality for functions of Poisson processes says `Var K_m ≤ E ∫ (D_z K)² λ(dz)`. Hence

`Var K_m ≤ m E ∫ |D_z K| λ(dz) = m (B + O + R)`,

where `B`, `O`, `R` are the parts of the integral that come from arrows, outside marks and recovery marks. The derivative of a mean in the logarithm of an intensity is the mean of the integral of `D_z` over the events of this kind. So

`B = θ ∂/∂θ E K_m`, `O = ε ∂/∂ε E K_m`, and `-R` is the derivative of `E K_m` in the logarithm of a common factor of all `μ_x`.

If all rates are multiplied by `s`, the window `[-T,0]` behaves like the window `[-sT,0]` with the old rates. So `B + O - R = T ∂/∂T E K_m`. This is not negative: if the window is made longer, the events in the old window stay the same in law, and every admissible family of the old window is admissible in the new one. So `R ≤ B + O`. Divide by `n²`:

`Var F_η ≤ 2η (θ ∂/∂θ + ε ∂/∂ε) E F_η`. **(1)**

Along the ray `(bθ, bε)` the operator on the right is the derivative in `log b`.

## 3. Theorem 1

For `1 ≤ b' ≤ b` let `f(b')` be the mean of `F_η` at `(b'θ, b'ε)`. By step 1 `f` is nondecreasing. If `f(1) ≤ 2δ`, there is nothing to prove. So let `f(b') ≥ f(1) > 2δ` for all `b'`.

`S` is increasing in arrows and outside marks, so `P(S ≤ δ)` is nonincreasing in `b'`, and it is at least `c` on the whole interval. On this event `F_η ≤ S ≤ δ < f(b')/2`. Hence `Var F_η ≥ c f(b')²/4`, and by (1)

`c f²/4 ≤ 2η df/d(log b')`, that is, `d(1/f)/d(log b') ≤ -c/(8η)`.

Integrate from 1 to `b`: `1/f(1) ≥ 1/f(b) + (c log b)/(8η) ≥ (c log b)/(8η)`. ∎

**The corollary.** Let `f = E F_η > 0` at `(θ,ε)`, let `0 ≤ δ < f/2`, and let `c = P(S ≤ δ)` at `(bθ,bε)`. If `c > 0`, Theorem 1 gives `f ≤ 8η/(c log b)`, so `c ≤ 8η/(f log b)`. Let `δ` increase to `f/2`. ∎

## 4. Theorem 2: the largest flow is the smallest cut

Fix the events. Make a finite directed graph. Its inner nodes are the pieces. Its edges are the steps that an infection path may make from one piece to another. A source is joined to each piece that begins at an outside mark. The last piece of each vertex `v` is joined to a node `v*`, and `v*` to a sink. Each inner node has capacity `m`, each `v*` has capacity 1, and edges have no bound.

Time increases along the edges between pieces, so there are no directed cycles, and all capacities are whole numbers. So a largest flow can be chosen with whole numbers, and it splits into paths from the source to the sink. These are infection paths, they end at different vertices, and each piece lies on at most `m` of them. A point lies on the same paths as its piece. So `K_m` is the size of the largest flow.

By the max-flow min-cut theorem for node capacities, `K_m` is the smallest value of `m |Z| + |V*|`, where `Z` is a set of pieces and `V*` a set of vertices `v` such that every infection path contains a piece of `Z` or ends in `V*`. For given `Z` the smallest `V*` is the set of all `v` at which an infection path ends that avoids `Z`. Choose one point in each piece of `Z`, and call the set of these points `Z` again. With `S_Z` for the share of the vertices at which an infection path ends that avoids these points,

`F_η = min_Z ( η |Z| + S_Z )`. **(2)**

Let `Z` be a set at which the minimum is reached. Then `η E|Z| ≤ E F_η` and `E S_Z ≤ E F_η`, and Theorem 1 gives Theorem 2. ∎

## 5. Theorem 3

Now points on the lines of vertices in `X` may lie on any number of paths. Take an event `z` that is not part of `G_X`. It is a recovery mark or an outside mark at some `x` outside `X`, or an arrow from `y` to `x` with `x` or `y` outside `X`. All paths that change when `z` is added contain points near `z` on the line of a vertex outside `X`: for an arrow either the points of `y` just before it, or the points of `x` just after it. So again `|D_z K| ≤ m`, with the same signs as before.

Given `G_X`, the other events still form independent Poisson processes with their old intensities. The Poincaré inequality, applied conditionally, gives

`E Var( K | G_X ) ≤ m E ∫ |D_z K| λ(dz)`, the integral over the events that are not part of `G_X`.

This integral is at most `B + O + R`, taken over all events, and `R ≤ B + O` as in section 2: the argument there uses only the signs, the change of time and the longer window, and none of these needs a bound for `K`. Divide by `n²`. ∎
