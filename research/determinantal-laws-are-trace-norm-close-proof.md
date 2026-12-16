---
rg: 2
id: determinantal-laws-are-trace-norm-close-proof
kind: route
title: "Walk along the segment from Q to Q'; each small step goes down a little and up a little"
target: determinantal-laws-are-trace-norm-close
requires: [ordered-determinantal-laws-couple-invariantly]
---

We use the required claim in this form: if `0 <= R <= R' <= 1` commute with `G`, there is a `G`-invariant coupling `(A, B)` of `P^R` and `P^(R')` with `A` contained in `B`. Then `P(x in B, x not in A) = R'(x,x) - R(x,x)` for every `x`. (For finite `W` and trivial `G` this is the domination theorem, see fact (a) in the proof of the required claim, with Strassen's theorem. The trivial group is allowed also for infinite `W`.)

**Away from 0 and 1.** Assume first that `d <= Q, Q' <= 1 - d` for some `d > 0`. Let `T = Q' - Q = T_+ - T_-` with `T_+, T_- >= 0`, `T_+ T_- = 0`, so `|T| = T_+ + T_-`. Then `|T_-| <= 1` in norm, and `T_+, T_-` commute with `G`, since they are limits of polynomials in `T`. Let `Q_t := Q + tT`. So `d <= Q_t <= 1 - d` for `0 <= t <= 1`.

Let `n >= 1/d` be an integer and `e = 1/n`. For `t = 0, e, 2e, ..., 1 - e` consider

    Q_t   >=   Q_t - e T_-   <=   Q_t - e T_- + e T_+  =  Q_(t+e).

The operator in the middle is at least `d - e >= 0`, and at most `1`. So both inequalities are between operators in `[0,1]` that commute with `G`. By the first paragraph there are invariant couplings of neighbours in which the two sets differ at `x` with probability `e T_-(x,x)` and `e T_+(x,x)`.
Glue all these `2n` couplings to one invariant chain of random sets, each conditionally independent of the earlier ones given the last. If the first and the final set differ at `x`, then some neighbours differ at `x`. So the first and the final set, which have the laws `P^Q` and `P^(Q')`, differ at `x` with probability at most `n (e T_-(x,x) + e T_+(x,x)) = |T|(x,x)`.

**General case.** For `0 < d < 1/2` let `Q^d = (1 - 2d) Q + d` and define `Q'^d` in the same way. These lie between `d` and `1 - d`, and `|Q^d - Q'^d| = (1 - 2d) |Q - Q'|`. Take the couplings that we have found, let `d -> 0`, and take a weak limit point. It is invariant. The matrix entries converge, so its marginals are `P^Q` and `P^(Q')`. The event that the two sets differ at `x` is open and closed, so the bound passes to the limit.

**The two special cases.** In 1, sum over `x`: the expected number of points where the sets differ is at most the trace of `|Q - Q'|`. If `Q <= Q'`, every coupling has at least the difference of the expected sizes, which is the trace of `Q' - Q`. In 2, `tau(T) = T(1,1)` at the unit element. QED
