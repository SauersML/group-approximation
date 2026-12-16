---
rg: 2
id: pinke-group-not-stable-in-finite-actions
kind: route
title: Pinke's group Z[1/2]^3 x| (SL_3(Z) x Z) is residually finite and not stable in finite actions, because of the infranormal Kazhdan subgroup Z^3 x| SL_3(Z)
target: residually-finite-group-not-stable-in-finite-actions
requires: []
---
Citation: J. Pinke, *arXiv:2610.35841*, Theorem 1.1. The proof below is the one in that paper. The paper credits the equality `q(H) = q(N)` to Kun and Thom, takes the group
from a family studied by Eckhardt, and says that the layered model extends an approximation of `BS(1,2)` by Thom.
The definition used there (Definition 2.4) is Definition 3.7 of Gohla--Thom, arXiv:2403.09582, for finitely
presented groups. The argument is short, and here it is.

**The group.** `G = Z[1/2]^3 x| (SL_3(Z) x Z)`, where `(B,k)` acts by `v -> 2^k B v`. Let `H = Z^3 x| SL_3(Z)` and let `t` be the generator of
the last factor. Then `t(u,B)t^(-1) = (2u,B)`, so `tHt^(-1)` is contained in `H`, and `G` is the ascending HNN extension of `H`. `H` is finitely presented and has
property (T), so `G` is finitely presented. `G` embeds in `GL_4(Z[1/2])`, so it is residually finite. The normal closure of `H` is
`N = Z[1/2]^3 x| SL_3(Z)`.

**Finite actions.** In a finite quotient `q` of `G` the groups `q(H)` and `q(tHt^(-1))` have the same order, so `q(t)` normalizes `q(H)`. So
`q(H) = q(N)`. Let `S` be a finite generating set of `H`. By (T) there is a constant `C` such that, in every finite `G`-set with an invariant probability measure `nu`,
the indicator function of a subset `B` is at squared distance at most `C max_(s in S) nu(sB + B)` from an `H`-invariant function, where `+` is the symmetric difference. That function is
also `N`-invariant. So `nu(gB + B) <= 4C max_(s in S) nu(sB + B)` for every `g` in `N`. This inequality passes to metric ultraproducts. So in an action that is weakly
contained in finite actions, every `H`-invariant measurable set is `N`-invariant.

**A sofic approximation.** Let `R = Z/2^n` and let `X_n` be the set of triples `(i, l, x)` with `0 <= i <= n`, `l` a row vector in `R^3` and `x` in `R`. Let
`(u,B)` in `H` act by `(i, l, x) -> (i, lB^(-1), x + 2^(n-i) l B^(-1) u)`. This is an action of `H`. Let `t` act by `i -> i+1` modulo `n+1`. The relations
`tht^(-1) = (2u,B)` hold outside of one of the `n+1` layers. Take the product with finite quotients of `G` that separate points. This is a sofic
approximation of `G`. Let `E_n` be the set of points with `i < n` for which the binary digit of `x` with weight `2^(n-i-1)` is 1. `H` changes `x` by multiples of
`2^(n-i)`, so `E_n` is invariant under `H`. The translation by half of the first basis vector is in `N`. In layer `i < n` it adds `2^(n-i-1) l_1` to `x`, so it changes the
digit exactly when `l_1` is odd, which is half of the points. In the limit action the `E_n` give an `H`-invariant set that is not `N`-invariant. So the limit action is not weakly contained in finite
actions. QED
