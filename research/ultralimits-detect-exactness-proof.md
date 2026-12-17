---
rg: 2
id: ultralimits-detect-exactness-proof
kind: route
title: Average equivariance for all measures with one bound becomes equivariance at every point by the minimax theorem
target: ultralimits-of-amenable-actions-detect-exactness
requires: []
---
Part 1 is Lemma 5.2.1 of Sayag's paper. Here is the proof of part 2.

**Notation.** For a probability `p` on `G` let `(k.p)(h) = p(k^-1 h)`. For a finite set `R` in `G` let `Prob(R)` be the probabilities on `R`. For a finite set `E` in `G` and a map `P: G -> Prob(R)` put

    b(P, x) = sum over k in E of || P_x - k.P_(k^-1 x) ||_1.

**The measures.** Choose generators `s_1, s_2, ...` of `G`, give `s_n` and its inverse the weight `n`, and let `l(g)` be the least total weight of a word for `g`. Then `l(gh) <= l(g) + l(h)`, `l(g^-1) = l(g)`, and at most `3^N` elements have `l <= N`, because there are `2·3^(m-1)` words of total weight `m >= 1`. Fix `t > log 3`. Then `Z = sum over g of e^(-t l(g))` is finite. Let `Q` be the set of all probabilities `η` on `G` with

    η(g^-1 x) <= e^(t l(g)) η(x)    for all g, x in G.

`Q` is convex, its members are positive at every point, and all of them have the majorant `min(1, e^(t l(g)) s)`. For `z` in `G` the measure `η_z(x) = e^(-t l(x z^-1)) / Z` is in `Q`, because `l(x z^-1) <= l(g) + l(g^-1 x z^-1)`. And `η_z(z) = 1/Z`.

**Step 1. An average bound for all of `Q` gives exactness.** Suppose:

(*) for every finite `E` and every `ε > 0` there is a finite `R` such that every `η` in `Q` has a map `P: G -> Prob(R)` with `sum over x of η(x) b(P,x) <= ε`.

Fix `E`, `ε` and this `R`. The maps `P: G -> Prob(R)` form a compact convex set in the product topology. The sum is convex and continuous in `P`, since `b <= 2|E|`, each `b(P,x)` depends on finitely many values of `P`, and `η` is summable. It is affine in `η`. By the minimax theorem there is one `P` with `sum η(x) b(P,x) <= ε` for all `η` in `Q`. Take `η = η_z`: then `b(P,z) <= Zε` for every `z` in `G`. The number `Z` does not depend on `E` and `ε`. So for every `E` and `ε` there is a map `P` from `G` to the probabilities on one finite set with `b(P,z) <= ε` at every `z`. It extends continuously to the Stone-Čech compactification of `G`. So the action of `G` there is topologically amenable, and this is equivalent to exactness (N. Ozawa; C. Anantharaman-Delaroche and J. Renault).

**Step 2. The sequence.** Let `G` be not exact. Then (*) fails for some `E` and `ε`. Choose finite sets `R_1, R_2, ...`, increasing, with union `G`. For each `i` there is an `η_i` in `Q` such that every `P: G -> Prob(R_i)` has `sum over x of η_i(x) b(P,x) > ε`.

Suppose that for some non-principal ultrafilter the ultralimit `(S, ν)` of the `(G, η_i)` is amenable. So there is an equivariant conditional expectation from `L^∞(G × S)` to `L^∞(S)`.

- *There is a finite `R` and a measurable `P: S -> Prob(R)` with `int sum over k in E of || P_x - k.P_(k^-1 x) ||_1 dν(x) < ε`.* The expectations that are given by such maps `P`, for all finite `R`, are dense in all expectations in the point-weak* topology, by the Hahn-Banach theorem. So by equivariance the tuples of the differences `P_x - k.P_(k^-1 x)`, `k` in `E`, have 0 in their weak closure in `L^1(G × S)^E`. They form a convex set, so 0 is in the norm closure.
- *Lift.* Bounded measurable functions on `S` are ultralimits of bounded sequences of functions on `G`, and integrals commute with the ultralimit. Lift the coordinates of `P`, replace negative values by 0 and divide by the sum over `R` where it is at least 1/2; elsewhere take any point of `R`. This gives maps `P_i: G -> Prob(R)`, with the same `R` for all `i`, whose ultralimit is `P`.
- *Contradiction.* For almost all `i` with respect to the ultrafilter `sum over x of η_i(x) b(P_i, x) < ε`. As the ultrafilter is not principal, there is such an `i` with `R` contained in `R_i`. This contradicts the choice of `η_i`.

So the ultralimit is not amenable, for every non-principal ultrafilter. ∎
