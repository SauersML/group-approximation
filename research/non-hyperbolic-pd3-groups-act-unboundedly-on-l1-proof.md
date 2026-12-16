---
rg: 2
id: non-hyperbolic-pd3-groups-act-unboundedly-on-l1-proof
kind: route
title: Rescaled best fillings of loops converge in an ultrapower to a cycle that a calibrating cocycle detects, and duality moves it to degree one
target: non-hyperbolic-pd3-groups-act-unboundedly-on-l1
requires:
  - pd-groups-hyperbolic-iff-bounded-flows-bound
---

## 1. A surface that cannot be filled

Let `G` be of type `FP_2` and not hyperbolic. Take the complex `X` and the area `A` of Section 1 of
`pd-groups-hyperbolic-iff-bounded-flows-bound-proof`. By Lemma 1 of
`pd-groups-hyperbolic-iff-bounded-flows-bound`, for every `i >= 1` there is a loop `gamma_i` with
`A(gamma_i) > i len(gamma_i)`. Choose a finite real 2-chain `S_i` with boundary `gamma_i` and `|S_i| <= (1+1/i) A(gamma_i)`. By Hahn--Banach there is a real
2-cochain `omega_i`, bounded by 1 on cells, which vanishes on all finite real 2-cycles and satisfies `omega_i(S_i) = A(gamma_i)`.

Let `L` be the ultrapower of `l^1(G)` along a free ultrafilter on the natural numbers. The norm is additive on positive elements, so `L` is an
`L^1`-space, and `G` acts on it by linear isometries that preserve the order. Let `C_*` be the free resolution of `Z` that starts with the cellular chains of
`X` in degrees at most 2. For `j <= 2` the module `C_j` is free of finite rank, so `C_j tensor_G L` is the ultrapower of `C_j tensor_G l^1(G)`, which is
the space of summable real chains on the `j`-cells.

Let `S` in `C_2 tensor_G L` be the class of the sequence `S_i/|S_i|`. Its boundary is the class of `gamma_i/|S_i|`. As `|S_i| >= A(gamma_i) > i len(gamma_i)`, the
norms tend to 0. So `S` is a cycle.

Let `omega` be the functional on `C_2 tensor_G L` that sends the class of `(T_i)` to the limit of `omega_i(T_i)` along the ultrafilter. Then `omega(S)` is the limit
of `A(gamma_i)/|S_i|`, which is 1. On the other hand `omega` vanishes on the image of `C_3 tensor_G L`. That image is spanned by elements `z tensor x`, where
`z` is a finite integral 2-cycle and `x` is the class of a bounded sequence `(x_i)` in `l^1(G)`. The element `z tensor x_i` is a summable combination of translates
of `z`, and `omega_i`, which is continuous for the `l^1`-norm, vanishes on it. So `S` is not a boundary and `H_2(G; L)` is nonzero. This is part 1.

## 2. Duality

Let `G` be a Poincare duality group of dimension `n`. It is of type `FP`, and `H^(n-2)(G; L_w) = H_2(G; L)`, which is nonzero.

*`n = 2`.* There is a nonzero `v` in `L` with `g v = w(g) v` for all `g`. As `G` preserves the order, `|v|` is invariant. So `|v|` is represented by
nonnegative functions of norm 1 in `l^1(G)` that are asymptotically invariant under every element, and `G` is amenable.

*`n = 3`.* There is a cocycle `b : G -> L_w` which is not a coboundary. So `v -> w(g) g v + b(g)` is an action of `G` on `L` by affine isometries without a
fixed point. If one orbit were bounded, the fixed point theorem of Bader, Gelander and Monod (*A fixed point theorem for `L^1` spaces*, Invent.
Math. 189 (2012), Theorem A) would give a fixed point. So the orbits are unbounded. This is part 2.

*Part 3.* The function `(x, y) -> |x - y|` on an `L^1`-space is conditionally of negative type. So `g -> |b(g)|` is a function conditionally of
negative type on `G`, and it is unbounded. It defines an affine isometric action on a Hilbert space with unbounded orbits. A group with
property (T) has no such action (Delorme). QED
