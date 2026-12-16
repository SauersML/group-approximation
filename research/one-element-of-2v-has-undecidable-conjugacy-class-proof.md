---
rg: 2
id: one-element-of-2v-has-undecidable-conjugacy-class-proof
kind: route
title: Adding a torsion element to a bouncing head gives nothing new, and adding any other element does
target: one-element-of-2v-has-undecidable-conjugacy-class
requires:
  - belk-bleak-2v-torsion-problem-is-undecidable
---

Write `X = C^2`. A *brick* is a product of two cylinders. The elements of `2V` are the homeomorphisms of `X` that map the
bricks of one finite partition to those of another by the canonical maps (prefix replacement in each coordinate). Every
nonempty clopen set is a finite disjoint union of bricks. A brick can be cut into two, so any two nonempty clopen sets have
partitions into the same number of bricks.

**Step 1. The element `u`.** Identify `X` with `{R,L} × C × C` by cutting the first coordinate once. Read a point `(q,ℓ,r)`
as a head in state `q` between two half-tapes, both read outward from the head. Put

- `u(R, ℓ, 0r) = (R, 0ℓ, r)` and `u(R, ℓ, 1r) = (L, ℓ, 1r)`,

- `u(L, 0ℓ, r) = (L, ℓ, 0r)` and `u(L, 1ℓ, r) = (R, 1ℓ, r)`.

The head moves over zeros and turns around at a 1. The four images are the points `(R,0*,*)`, `(L,*,1*)`, `(L,*,0*)`,
`(R,1*,*)`. They partition `X`, so `u` is in `2V`.

**Step 2. Orbits of `u`.** (a) Let `a, b >= 0` and `n = a + b`. On the brick of points `(R, 0^a 1..., 0^b 1...)` the head
visits the `n+1` positions between the two 1's, once in each state. So the `2(n+1)` images of the brick are disjoint and
`u^(2(n+1))` is the identity on it. So for every even `d >= 2` there is a brick `T_d` such that
`T_d, u T_d, ..., u^(d-1) T_d` are disjoint and `u^d` is the identity on `T_d`.

(b) Let `E'` be the closed set of points with `ℓ = 0^∞` or `r = 0^∞`. By (a), every other point has a neighbourhood on which
some power `u^d`, `d >= 1`, is the identity (each such point, in either state, is in one of the images in (a)).

(c) *Every nonempty closed `u`-invariant subset `M` of `E'` contains a fixed point of `u`.* The points `(R,0^∞,0^∞)` and
`(L,0^∞,0^∞)` are fixed. Let `r = 0^∞`. If the state is `R`, then `u^n(R,ℓ,0^∞) = (R,0^nℓ,0^∞)` converges to a fixed point.
If the state is `L`, then either `ℓ = 0^∞`, and the point is fixed, or the head reaches a 1 on the left and turns, and we are
in the case of state `R`. The case `ℓ = 0^∞` is symmetric.

**Step 3. Reduction.** Let `f` be in `2V`. Cut `X` into two bricks `B_0`, `B_1` with canonical maps `b_j : X -> B_j`, and put
`σ(f)(b_0 x) = b_1 x`, `σ(f)(b_1 x) = b_0 f(x)`. Then `σ(f)` is in `2V`, `σ(f)^2` acts as `f` on both bricks, and `σ(f)` has
no fixed point. Cut `X` into two bricks `X_0`, `X_1` with canonical maps `c_j : X -> X_j`, and let `F` act as
`c_0 σ(f) c_0^(-1)` on `X_0` and as `c_1 u c_1^(-1)` on `X_1`. A word for `F` can be computed from a word for `f`: `F` is
given by a table of bricks, and one can search for a word with that table. We show:

- (i) if `f` has finite order, then `F` is conjugate to `u` in `2V`;

- (ii) if `f` has infinite order, then `F × id` and `u × id` are not conjugate in `Homeo(X × Y)`, for any nonempty compact
  Hausdorff space `Y`.

**Step 4. Proof of (i).** Let `h = σ(f)`. It has finite order. *For every `d`, the set of fixed points of `h^d` is clopen.*
It is closed. Let `x` be a fixed point of `h^d`. Near `x`, `h^d` replaces a prefix `α_i` by `β_i` in coordinate `i = 1, 2`.
If `α_i = β_i` for both `i`, then `h^d` is the identity near `x`. Otherwise, say `α_1 ≠ β_1`. As `x` is fixed,
`x_1 = α_1 w = β_1 w`, so one of the two words is a proper prefix of the other. So `h^d` or its inverse, say `h^d`, contracts
the first coordinate strictly towards `x_1` near `x`. Also `x_2 = α_2 w' = β_2 w'` for some `w'`, so `h^d` maps a point
`(y_1, x_2)` near `x` to a point `(y'_1, x_2)`. If `y_1 ≠ x_1` is close to `x_1`, the images of `(y_1,x_2)` under the powers
of `h^d` converge to `x` and never reach it. So `h^d` has infinite order, a contradiction.

So the set `P_d` of points of exact period `d` is clopen, and it is empty for all but finitely many `d`. Let `D` be the set
of `d` with `P_d` nonempty. All `d` in `D` are even, as `h` exchanges `B_0` and `B_1`. The group `Z/d` acts freely on `P_d`,
so there is a clopen `Z_d` such that `P_d` is the disjoint union of `Z_d, hZ_d, ..., h^(d-1)Z_d`. (Cover `P_d` by finitely
many clopen sets that are disjoint from their translates, and choose greedily.)

For `d` in `D` let `T_d` be as in step 2(a) and let `Y_d` be the union of its `d` images. The sets `Y_d` are disjoint for
different `d`, since the periods differ. Choose a bijection `ψ_d` from `c_0 Z_d ∪ c_1 T_d` to `T_d` that maps bricks to
bricks by canonical maps. Define `φ : X -> X` by `φ(F^i z) = u^i ψ_d(z)` for `z` in `c_0 Z_d ∪ c_1 T_d` and `0 <= i < d`, and
by `φ = c_1^(-1)` on the rest, which is `c_1(X \ ∪_d Y_d)`. On `c_0 Z_d ∪ c_1 T_d` the map `F^d` is the identity, and `u^d`
is the identity on `T_d`. So `φF = uφ`. The map `φ` is a bijection, and it is made of finitely many canonical maps of bricks.
So `φ` is in `2V`, and `φFφ^(-1) = u`.

**Step 5. Proof of (ii).** For a homeomorphism `g` of a compact Hausdorff space let `E(g)` be the complement of the union
over `d >= 1` of the interiors of the fixed point sets of `g^d`. It is closed and invariant. Consider the property

- (*) every nonempty closed `g`-invariant subset of `E(g)` contains a fixed point of `g`.

It is invariant under conjugation by homeomorphisms. We have `E(g × id) = E(g) × Y`, because the fixed point set of
`g^d × id` is that of `g^d` times `Y`.

*`u × id` has (*).* By step 2(b), `E(u)` is contained in `E'`. Let `M` be a nonempty closed invariant subset of `E(u) × Y`,
and `(x,y)` in `M`. The set of `x'` with `(x',y)` in `M` is nonempty, closed and `u`-invariant, and it lies in `E'`. So by
step 2(c) it contains a fixed point of `u`.

*`F × id` does not have (*).* If `E(σ(f))` were empty, then by compactness finitely many of the interiors would cover `X`,
and a common multiple `d` would give `σ(f)^d = 1`. As `σ(f)^2` acts as `f` on `B_0`, `f` would have finite order. So
`E(σ(f))` is not empty. Then `c_0 E(σ(f)) × Y` is a nonempty closed invariant subset of `E(F × id)`, and it contains no fixed
point, because `σ(f)` has none.

**Step 6. Conclusion.** Let `2V ≤ H ≤ Homeo(C^S)`, and let `Y` be the product of the other coordinates (a point if there are
none). By (i) and (ii), `f` has finite order iff `F` is conjugate to `u` in `H`. By
`belk-bleak-2v-torsion-problem-is-undecidable` no algorithm decides the first. So none decides the second. The map `f ↦ F`
was defined without `S` and `H`. ∎
