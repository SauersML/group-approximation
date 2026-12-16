---
rg: 2
id: slow-germ-groupoids-do-not-force-amenability-proof
kind: route
title: "Proposition 3.3 of the paper that asks the question, applied to a contracting group that is not amenable"
target: slow-germ-groupoids-do-not-force-amenability
requires:
  - contracting-group-that-is-not-amenable
---

Let `G` be the group of `contracting-group-that-is-not-amenable`. It is finitely generated, contracting and not amenable. It acts faithfully by automorphisms on the tree of finite words in `X`, so it acts faithfully by homeomorphisms on the compact space of infinite words.

Proposition 3.3 of Nekrashevych, arXiv:1501.00722v1, p. 10, says for every contracting self-similar group with a finite generating set `S` and contraction coefficient `lambda < 1`: the growth `gamma(n,S)` and the complexity `delta(n,S)` of the groupoid of germs of the action on infinite words satisfy

    lim sup log gamma(n,S) / log n  <=  log|X| / (-log lambda),      lim sup log delta(n,S) / log n  <=  log|X| / (-log lambda).

So both are bounded by polynomials if `0 < lambda < 1`. (If `lambda = 0`, use any number in `(0,1)` in its place, as the proof there does.)

*The coefficient of `G`.* In the paper a group is called contracting if `lambda < 1`, where `lambda` is defined by the quotients of the length of a section at a word of length `n` and the length of the element. One has to take the `n`-th root of this quotient. The root is missing in the formula printed on p. 10, but the example after it (coefficient 1/2 for the adding machine) and the proof need it: what the proof uses is that for every `rho` in `(lambda, 1)` there are `n_0` and `l_0` such that `l(g|v) <= rho^(n_0) l(g)` for all words `v` of length `n_0` and all `g` with `l(g) > l_0`. For `G` and the generating set `S = Q u m(Q)`: a product of `k >= 1` elements of `S` contains at most `k` elements of `m(Q)`, and by Section 2 of `contracting-group-that-is-not-amenable-proof` its sections at letters contain at most `(k+1)/2` elements of `m(Q)` when written with alternating factors, so they have length at most `k + 2`. Repeat this `n` times: the sections at words of length `n` contain at most `k/2^n + 1` elements of `m(Q)`, so they have length at most `k/2^(n-1) + 3`. So the quotient of the lengths tends to at most `2^(1-n)` for `k -> infinity`, the `n`-th root of this tends to `1/2`, and `lambda <= 1/2`. So both functions grow at most like `n^(log2|X| + e)` for every `e > 0`. QED
