---
rg: 2
id: centred-stars-bound-the-energy-of-a-full-deck-proof
kind: route
title: "Take the mean off the square roots before the gap is used: extended by zero they are then orthogonal to the constants, and nothing is lost on the places of the witness set"
target: centred-stars-bound-the-energy-of-a-full-deck
requires: [stars-of-partners-bound-the-energy-of-a-full-deck]
---

**Setting.** Notation of the claim. `ψ` is a unit vector in one irreducible representation of layer `k`, `<τ> = <ψ,τψ>`, and `s` is the mean of `1-<τ_xy>` over the links. There are `Nd/2` links, so `<ψ,Lψ> = sN/2`. We show `s >= 2λ_2 C(v) - o(1)`. `L` does not mix representations, so this is enough. **[S]** is Theorem 1 of `stars-of-partners-bound-the-energy-of-a-full-deck`. Functions have values in operators with the Hilbert-Schmidt norm.

Put each place in `A` with chance `a`, in `B` with chance `a`, else in none, independently. `ψ` does not know this choice. `K` is the set of the places outside `A`, `f_x` for `x` in `K` the square root of the joint state of `x` and `A`, and `m_1(x)` the number of neighbours of `x` in `A`. `E` is the mean over the choice.

## 1. Every link counts for both sides

For a link `xy` let `A' = A \ {x,y}` and `B' = B \ {x,y}`. By the first part of [S]

    1-<τ_xy>  >=  ( |f^{A'}_x-f^{A'}_y|² + |f^{B'}_x-f^{B'}_y|² )/4.

`A'` and `B'` have the same law, so the mean of the right side is half the mean of `|f^{A'}_x-f^{A'}_y|²`. The event that `x` and `y` lie outside `A` has chance `(1-a)²` and is independent of `A'`, and on it `A' = A`. So with

    𝓔  =  (1/d) sum over the links xy inside K of |f_x-f_y|²

we get `E𝓔 <= (1-a)² (1/d)(Nd/2) 2s`, that is

    E 𝓔  <=  (1-a)² s N.                                                                                  (1)

## 2. The gap, after the mean is taken off

Let `c_0` be the plain mean of `f_x` over `K`. Let `φ_x = f_x-c_0` on `K` and `φ_x = 0` on `A`. The sum of `φ` over all `N` places is 0. So `<φ,Pφ> <= μ|φ|²`. A place `x` in `K` has `d-m_1(x)` links inside `K`. Hence

    𝓔  =  (1/d) sum over the links inside K of |φ_x-φ_y|²  =  sum_{x in K} (1-m_1(x)/d)|φ_x|² - <φ,Pφ>
       >=  sum_{x in K} (1-μ-m_1(x)/d) |f_x-c_0|².                                                         (2)

(In Theorem 2 of the page on stars `f` itself is extended by 0. Then the mean of `f` meets the eigenvalue 1, although it is not there on `A`, and this is the loss.)

Let `w_x = max(0, 1-μ-m_1(x)/d)`. Where the bracket in (2) is negative we use `|f_x-c_0|² <= 4`. And `sum w_x|f_x-c_0|²` is at least `(1-|f̄|²) sum w_x`, where `f̄` is the mean of `f_x` over `K` with the weights `w_x`, because `|f_x| = 1`. Each place lies in `K` with chance `1-a`, and then `m_1(x)` is binomial with `d` trials, on every graph. So `sum_{x in K} w_x = (1-a)ΠN` up to `o(N)`, outside a small event. Take the mean of (2) and use (1). With `W = E|f̄|²`, after division by `(1-a)²N`,

    s  >=  κ(1-W) - ε - o(1).                                                                             (3)

## 3. The mean is short

Use the second part of [S] with the witnesses `A`, the set `K`, the weights `π_x = w_x` and `b_x = β/m(x)`. The partners of `x` are its neighbours in `A`, or, in the second case, all places of `A` within distance 2; `m(x)` is their number. If there is none, or if in the second case there is no tree around `x`, then `x` has no partner. By [S], `r_x = (1+b_x)/(1+b_x(m+1)) = (m+β)/(m+β(m+1))`. This is 1 for `m = 0`, too. The numbers `w_x` and `b_x` are bounded. The mean of the sum of the `w_x` is at least a fixed share of `N`, as [S] asks, because a place without neighbours in `A` has the weight `1-μ`. The rule may depend on `μ`, and so change along the sequence of graphs; [S] is uniform in the rule, given these bounds.

*The rule is fair.* First case: let `z` be in `A` and `x` a neighbour of `z`. Then `x` is in `K` with chance `1-a`, and the number of its other neighbours in `A` is binomial with `d-1` trials, whatever the graph is. So the mean load is the same for all `z`. Second case: the same holds for all `z` with a tree around them.

So for every `η > 0` and large `N`, in a suitable realisation of `ψ`,

    W  <=  c(1+Z) + η,        Z  =  E mean over x of b_x sum over its partners z of (1-<τ_xz>),

where "mean over `x`" is taken with the weights `w_x`. (1), (2) and (3) hold in every realisation.

*The cost.* For an ordered pair `(x,z)` at distance `j` let `γ_j` be the mean of `w_x b_x` on the event that `x` is in `K` and `z` in `A`. It is the same for all such pairs (for `j = 2`: with a tree around them). There are `d` places at distance 1 from `x`, and `dD` at distance 2. So `dγ_1 = (1-a) E[w β m_1/m]` and `dDγ_2 = (1-a) E[w β m_2/m]`, with the binomial numbers of the claim and `m >= 1`.

* The sum of `1-<τ_xz>` over the ordered pairs at distance 1 is `dsN`.
* Over the ordered pairs at distance 2 it is at most `2d²sN`. For this, take the octopus inequality at each place `z` with neighbours `x_1, ..., x_d`: `(1/d) sum_i (1-τ_{zx_i}) >= (1/d²) sum_{i<j} (1-τ_{x_ix_j})`. Sum over `z`: on the left each link occurs twice, which gives `sN`.

The sum of the weights is `(1-a)ΠN` up to `o(N)`. So `(1-a)ΠN Z <= γ_1 dsN + γ_2 2d²sN + o(N)`, and

    Z  <=  (sβ/Π) E[ w (m_1 + 2d m_2/D)/m ; m >= 1 ] + o(1)  =  sΓ + o(1).

## 4. The end

(3) and section 3 give `s >= κ(1-c-cΓs) - ε - κη - o(1)`, so `s(1+κΓc) >= κ(1-c) - ε - κη - o(1)`. As `s` does not depend on the realisation, we may let `η -> 0`. This is `s >= 2λ_2C(v) - o(1)`. The error is uniform in the graph, in `k` and in `ψ`, for given `d, a, β`, a lower bound for `λ_2`, and in the second case the number of places without a tree.

*The remarks.* `Π >= E(1-μ-m_1/d) = 1-μ-a`, so `κ >= 1-μ/(1-a)`. For neighbours only `q = m`, so `Γ <= β`. ∎
