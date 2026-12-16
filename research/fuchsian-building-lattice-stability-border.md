---
rg: 2
id: fuchsian-building-lattice-stability-border
kind: claim
title: "Open: among the graph products of cyclic groups Z/q over a p-cycle, exactly those with q <= p-2 are flexibly Hilbert-Schmidt stable"
root: true
distinct_from:
  two-orbifold-groups-are-flexibly-hs-stable: that is the case of the hyperbolic plane, q = 2, and is proved; this asks for buildings that branch.
  racg-stability-is-decided-by-f2xf2: that asks which right-angled Coxeter groups are stable; here the graph is a cycle and the vertex groups grow.
---
**Question.** Let p >= 5, q >= 2, and let G(p,q) = < x_1,...,x_p | x_i^q = [x_i,x_{i+1}] = 1, i mod p > be the graph product of p copies of Z/q over the p-cycle. Is G(p,q) flexibly Hilbert-Schmidt stable exactly when q <= p-2? Is the right-angled Artin group of the p-cycle, the case q = infinity, not flexibly stable?

**Why this border.** G(p,q) acts simply transitively on the chambers of Bourdon's building I(p,q), in which right-angled p-gons are glued so that every edge lies in q of them. For q = 2 it is the hyperbolic plane. To correct an almost representation one solves a linear equation whose obstruction lies in second cohomology with matrix coefficients. For the regular representation the obstruction is the second l2-Betti number, and

*for p >= 5: b_2^(2)(G(p,q)) = 0 if and only if q <= p-2, if and only if the boundary of I(p,q) has conformal dimension less than 2.*

Proof. Bourdon's formula says that the conformal dimension is 1 + log(q-1)/arccosh((p-2)/2). It is less than 2 exactly when q-1 + 1/(q-1) < p-2, that is q^2 - pq + p < 0, that is q <= p-2. In this case the second l2-cohomology vanishes by Bourdon's theorem. (Both statements are quoted, with sources, in Gamm and Thom, https://arxiv.org/abs/2607.17670, Theorems 6.2 and 6.3.) The Euler characteristic of G(p,q) is 1 - p/q + p/q^2 = (q^2 - pq + p)/q^2. If q >= p-1 it is positive, and as b_0^(2) = 0, the second l2-Betti number is positive.

So the pentagon stays on the good side for Z/2 and Z/3 and leaves it at Z/4. For the right-angled Artin group of the p-cycle the Euler characteristic is 1 - p + p = 1, so b_2^(2) >= 1: **the pentagon Artin group lies outside the reach of the method, for a reason and not for lack of technique.** This does not prove that it is unstable.

**What is known.**
- q = 2: flexibly stable for all p >= 5 (`polygon-coxeter-groups-are-flexibly-hs-stable`, and `two-orbifold-groups-are-flexibly-hs-stable`).
- p = 4: G(4,q) is a product of two free products Z/q * Z/q. For q >= 3 it contains F_2 x F_2 as a subgroup of finite index and is not flexibly stable (`virtual-f2xf2-retract-forbids-flexible-stability`); for q = 2 it is virtually abelian and stable. This agrees with the sign of q^2 - 4q + 4, which is 0 for q = 2 and positive for q >= 3.
- Fournier-Facio and Willett, https://arxiv.org/abs/2603.18456, version 2, page 6, Question 1.7, ask whether right-angled Artin groups without induced squares have the lifting property, and name the pentagon as unknown.

The first open case is the pentagon with q = 3.

## Attempts

**Carrying over the heat flow (2026-12-16, does not work as it stands).** With E_i the average of x -> gxg^* over g in the i-th group Z/q, the operator of the linear problem is L = E_1 + ... + E_p, as for polygons. Two steps break for q >= 3.

1. *The flow no longer contracts the operator norm.* 1 - E_i is (1 - Ad(x_i))/2 for q = 2, of norm at most 1. For q >= 3 it is 1 - 1/q minus the sum of q-1 conjugations divided by q, and the operator norm of e^{-tL} can only be bounded by e^{tp(q-2)/q}. Geometrically: moving a unit of curvature across an edge replaces it by q-1 units of the opposite sign. The total mass at distance n grows like e^{(Q-1)n} and the 2-norm in the regular representation decays like e^{-(2-Q)n/2}, where Q is the conformal dimension, in the normalisation where a ball of radius n has e^{Qn} chambers. (This is a heuristic count.) So for Q < 2 a step of length n = c log(1/h) still gains a fixed power of h in the 2-norm and loses a small power in the operator norm. But the gain in one round is then limited: the error goes from h to h^{1+c'} with a fixed c' > 0, while repairing the gap squares it, from k to about k^2. The iteration needs c' > 1.
2. *The kernel of L is not given by intertwiners.* For q = 2, Lx = 0 means that x anticommutes with all mirrors, so a gap for this can be created by bending on a small subspace. For q >= 3, Lx = 0 only says that all the averages E_i x vanish. In finite-dimensional representations the space of such x is second cohomology with coefficients in matrices; it can be large, and we know no reason why a small projection should meet all of it.

*What would revive it:* a replacement for the spectral gap that controls E_1 + ... + E_p directly, for instance by attaching a representation close to the regular one, in which l2-cohomology does the work, and a gap repair that costs less than a square.
