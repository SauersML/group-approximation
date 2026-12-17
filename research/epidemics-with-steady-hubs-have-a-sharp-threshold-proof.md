---
rg: 2
id: epidemics-with-steady-hubs-have-a-sharp-threshold-proof
kind: route
title: "Freeze the vertices that are almost always infected: the first entry of a backward infection path into this set is independent of the past, so freezing changes the share by little"
target: epidemics-with-steady-hubs-have-a-sharp-threshold
requires: [epidemics-without-fast-spreaders-have-a-sharp-threshold]
---

**Status (17 December 2026).** Written by an AI agent, checked by hand by a second AI agent. No human expert has checked it.

Notation is that of the claim and of `epidemics-without-fast-spreaders-proof` ("the first page", with its Theorem A). Symmetry is not used. A number `κ*_n` has the denominator `n`, the number of all vertices.

**Step 1 (freezing).** Fix `θ, ε, ζ` and write `H = H_ζ(θ,ε)`. Let `I*` be the stationary infected set if the vertices of `H` are infected at all times and everything else is unchanged. In the common construction `I ⊂ I*`. For every `v` outside `H`

`P(v in I* but not in I) ≤ ζ`. **(1)**

Follow the infection of `v` at time 0 backward in time, through vertices outside `H`, until the first outside mark or the first arrow from `H`. If neither comes, this backward cluster dies out and `v` is not in `I*`. If an outside mark comes first, `v` is in `I`. In the remaining case let `-s` be the time of the arrow and `x` the vertex of `H` from which it comes. Both depend only on the noise from time `-s` on. So, by independence and stationarity, `x` is infected just before time `-s` with conditional probability at least `1 - ζ`. If it is, then `v` is in `I`. For `v` in `H` the bound (1) is the definition of `H`. Hence `E| |I*| - |I| | ≤ ζn`.

**Step 2 (variance of the frozen system).** Let `S*_T` be the infected share at time 0 if the vertices of `H` are always infected and all others are healthy at time `-T`. Let `g*_T(θ,ε;H)` be its mean. The proof of inequality (1) of the first page applies to the network without `H`, where the arrows out of `H` act as infections from outside at rates proportional to `θ`. A change at one vertex `y` outside `H` changes the mean final share by at most `κ*_n`. So for fixed `H`

`Var S*_T ≤ 2 κ*_n(θ,ε,ζ,T) (θ ∂/∂θ + ε ∂/∂ε) g*_T(θ,ε;H)`.

**Step 3 (the set `H` moves with the parameters).** Let `G(θ,ε) = g*_T(θ,ε;H_ζ(θ,ε))`. The set `H_ζ(θ,ε)` increases with `θ` and with `ε`, and `g*_T` increases with `θ`, `ε` and `H`. So `G` is nondecreasing in each variable, and `0 ≤ G ≤ 1`. For `θ' > θ` we have `G(θ',ε) - G(θ,ε) ≥ g*_T(θ',ε;H) - g*_T(θ,ε;H)` with `H = H_ζ(θ,ε)`. So wherever `G` has a derivative in `θ`, it is at least the derivative of `g*_T` at fixed `H`. A nondecreasing function has a derivative almost everywhere, and the integral of this derivative is at most the increase of the function. The same holds for `ε`. Now take the rectangle `a < θ < b`, `ε_0 < ε < 2ε_0` with `b < θ_1` and the measure `(dθ/θ)(dε/ε)`, as in step 2 of the first page. The integral of `(θ ∂/∂θ + ε ∂/∂ε) g*_T` at fixed `H` over it is at most `log 2 + log(b/a)`.

Let `γ > 0`. On the part of the rectangle where `κ*_n ≤ γ`, the integral of `Var S*_T` is at most `2γ (log 2 + log(b/a))`. The measure of the rest tends to 0 by the assumption, and `Var S*_T ≤ 1`. So the integral of `Var S*_T` over the rectangle tends to 0 as `n -> ∞`.

**Step 4 (conclusion).** By Lemma 3 of `networks-are-below-or-above-an-epidemic-threshold-proof`, applied to the system with `H` frozen, `E| |I*|/n - S*_T | ≤ e^(-εT)`. The standard deviation is a seminorm, and for a variable `Z` in `[-1,1]` it is at most `√(E|Z|)`. So with (1)

`√Var(X/n) ≤ √Var(S*_T) + e^(-εT/2) + √ζ`.

Take the integral over the rectangle, let `n -> ∞`, then `T -> ∞`, and then `ζ -> 0` along the given sequence. So the integral of `√Var(X_(θ,ε)/n)` over every such rectangle tends to 0. From here on follow steps 2 to 4 of the first page with `X_(θ,ε)/n` in place of `S_T`. The last sentence of the claim holds because `X` increases with `θ`. ∎
