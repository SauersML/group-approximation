---
rg: 2
id: loops-cost-the-excess-of-p-c-over-the-tree-value-proof
kind: route
title: "Close one edge and compare its two clusters by Harris' inequality; an elementary identity then shows that the tree is the extreme case"
target: loops-cost-the-excess-of-p-c-over-the-tree-value
requires: []
---

Notation as in the claim, `0 < p < p_c`, so `χ(p)` is finite. Let `v` be a neighbour of 0. Let `C(0)` and `C(v)` be the clusters of 0 and `v` after removing the edge between them, and

    Y = E|C(0)|,    A = E[ |C(v)| ; 0 and v not connected ],    J = E[ |C(0)| |C(v)| ; 0 and v not connected ].

By symmetry `E|C(v)| = Y`, so `A = rY` with `0 < r < 1`: without the edge, 0 and `v` can still be connected by a way around.

**Two formulas.** Opening the edge adds `C(v)` to the cluster of 0 if the two are not connected. So `χ = Y + pA`. By Russo's formula, by translation invariance and since all edges are equivalent, `χ' = W J`.

**`J` is at most `A Y`.** Given `C(0)`, let `f(C(0))` be the mean of `|C(v)|` on the event that `v` is not in `C(0)`, computed with the edges that do not touch `C(0)`. It decreases when `C(0)` grows. So `|C(0)|` increases with the configuration and `f(C(0))` decreases, and Harris' inequality gives

    J = E[ |C(0)| f(C(0)) ]  ≤  E|C(0)| · E f(C(0))  =  Y A.

**The tree is extreme.** With `A = rY`,

    χ^2 - (1+p)^2 A Y  =  Y^2 ( (1+pr)^2 - (1+p)^2 r )  =  Y^2 (1-r)(1 - p^2 r)  >  0.

So `(1+p)^2 J ≤ (1+p)^2 A Y < χ^2`, which is `l > 0`. And `J > 0` gives `l < 1`. On the regular tree 0 and `v` are never connected without the edge, so `r = 1`. The two clusters are independent there, so `J = AY`, and both steps are equalities. This proves part 1.

**The integral.** By definition `(1/χ)' = -χ'/χ^2 = -W (1-l)/(1+p)^2`. The function `1/χ` is 1 at `p = 0` and tends to 0 at `p_c` (Aizenman and Newman). Integrating from 0 to `p_c`,

    1  =  W ∫_0^(p_c) (1-l)/(1+p)^2 dp  =  W p_c/(1+p_c) - W ∫_0^(p_c) l/(1+p)^2 dp.

Multiply by `1 + p_c` and rearrange. QED
