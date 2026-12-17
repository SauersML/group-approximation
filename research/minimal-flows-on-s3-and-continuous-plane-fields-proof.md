---
rg: 2
id: minimal-flows-on-s3-and-continuous-plane-fields-proof
kind: route
title: "Leaves through a point with only one complete leaf never cross; order them, blow the plane field up to a true foliation of a three-sphere, and use Novikov's theorem"
target: minimal-flows-on-s3-and-continuous-plane-fields
requires: []
---

Setting as in the claim.

## Theorem 1

### Preparation
**(a) Leaves consist of orbits, and orbits cut them.** `X` is tangent to `L`, and orbits of `X` are unique. So `L` contains with a point its
whole orbit. `L` is simply connected and carries a field without zeros, so it is a plane. By Poincare-Bendixson each orbit is a closed line in `L` and
cuts `L` into two sides.

**(b) Every point lies on a complete leaf.** Take a maximal simply connected surface through `p` that consists of orbits and is tangent to `E`. If it is not
complete, some path of finite length in it leaves all compact sets and converges in `S^3` to a point `y`. In a small disc across the flow at `y` the path
runs along one integral curve of `E` that ends at `y`. Continue this curve beyond `y` (Peano) and add the orbits of the new piece. The result is
Hausdorff: a point of the old surface over the orbit of `y` that is a limit of the same orbits, at the same time, would lie in the same component over a
flow box, and there the orbits are given by their place on the curve. It is simply connected, since a strip was glued along a strip. So the first surface wasn't maximal.
(Several new orbits may be limits of the same old orbits. Then the leaf branches. This is allowed here.)

**(c) Exchange.** If two complete leaves share an orbit `O`, then one side of `O` in the first, `O`, and the other side of `O` in the second form a
complete leaf again.

**(d) Height.** Let `Z` be a smooth field across `E`. If `L'` starts close to a point of `L`, one can follow it along a path in `L` as long as it stays
close, as a graph over `L` with a height `h` in the direction of `Z`. `h = 0` at a point means that `L` and `L'` share the orbit there. *`L` and `L'` don't
cross* if `h` never takes both signs along one path.

### Step 1. If `p` lies on only one complete leaf `L`, then `L` doesn't cross itself
Let `L_1`, `L_2` be two copies of `L`, with the marks `p_1`, `p_2` over `p`, compared from two different points of `L` that lie close together in `S^3`.

*One side always agrees.* Let `L_1` and `L_2` share the orbit `O`. Say `p_1` lies to the left of `O` or on `O`. Exchange: the left side of `L_1` with the right
side of `L_2` is a complete leaf through `p_1`, so it is `L_1`, and the right sides agree. (If `p_2` lies to the right of `O`, the same new leaf also contains `p_2`, so it is `L_2`
as well, and the two agree everywhere.)

*They part at one orbit only.* Let `K` be the set of all orbits of `L_1` that one reaches from `O` by paths along which the two agree. (So `K` can't jump over an orbit `R` at its edge: a path that
goes on beyond `R` first meets the orbits next to `R`, and if the two agreed there, `R` wouldn't be at the edge.) Suppose `K` is not all of `L_1`.
Let `R` be an orbit at the edge of `K`. Beyond `R` they don't agree, so they agree on the whole other side of `R`. So `K` is this
closed side of `R`, and `R` is the only orbit at its edge.

*Just beyond `R` the height has one sign.* In a small disc across `R` let the place `x > 0` be beyond `R`. Suppose there are zeros of `h` with `x -> 0`. There are also
places `x'` with `h != 0` arbitrarily close to 0, because `R` is at the edge. Take a zero `x < x'`. The side of its orbit that contains `x'` doesn't agree, so the
side that contains `R` does, and `K` would be larger. So `h` has no zeros for small `x > 0`, and one sign. The flow keeps this sign along `R`.
Call it the sign of `K`.

*No crossing.* Follow `L_2` along a path in `L_1`. Give each point of the path a sign: the sign of `h` if `h != 0`, and the sign of its `K` if `h = 0`. By the last
paragraph this sign is locally constant, so it is constant. So `h` doesn't take both signs. (If the two agree everywhere, `h = 0`.)

### Step 2. A closed family without crossings
Let `F` be the set of all copies of `L` with any base point, together with their limits. The surfaces tangent to `E` are graphs over discs of one
fixed size, with one modulus of continuity for the slopes. So `F` is compact (convergence in `C^1` on compact sets; if a limit is not simply connected, take its universal
cover). Leaves are only ever compared along paths, so passing to the universal cover changes nothing. If `h` takes both signs along one path, the same
holds for all leaves close to the two, because a strict sign at a point is an open condition. So it would already happen for copies of `L`, against step 1. Hence members of `F` don't cross. The set of base points is closed, not empty and invariant, so it is all of `S^3`.

### Step 3. Order without gaps
Let `J` be a short piece of a `Z`-orbit, and `T(J)` the set of members of `F` with base point in `J`. Order them by the height of the base point; for the same base point put
`L <= L'` if `h >= 0` wherever it is defined.
- *This is a total order.* If `h = 0` everywhere, the leaves agree. For the same base point `h` can't have different signs on two different paths: joined at the base point they are one path, and
  along it `h` has only one sign. *Transitive:* let `K` be the region where three leaves agree. Near the edge of `K` all
  three are close, and the heights add up.
- *It is closed*, because a strict sign is visible nearby.
- *No gaps.* Let `L < L'`. Different base points: take a member of `F` through a point between them. Same base point: near the edge of the region where they agree there
  is a point strictly between them, reached by a path along which they are close. A member of `F` through this point stays between them along the way back, since nothing crosses. So it lies strictly between them.
So `T(J)` is a compact connected ordered metrizable space, that is, an interval.

### Step 4. A true foliation, and the end
A member of `F` near a given one is described by the place of its base point along the leaf (a disc) and by an element of `T(J)`. So `F` is a closed 3-manifold with a foliation
of class `C^0` whose leaves are immersed in `S^3` as surfaces tangent to `E`. The map from `F` to `S^3`, member -> base point, is continuous and onto, and its
point inverses are points or closed intervals. So it is a homotopy equivalence (Smale 1957), and `F` is a simply connected closed 3-manifold, that is, `S^3`. By Solodov's version
of Novikov's theorem the foliation has a compact leaf. Its image in `S^3` is compact, consists of whole orbits and has measure 0. So the flow is not minimal. Contradiction.

*The uniform form.* Let `B(R,d)` be the closed set of points with two complete leaves that are at least `d` apart within leaf distance `R`. The union over all `R, d` is `S^3`. By Baire one
`B(R,d)` contains an open set, and by minimality finitely many images of it under the flow cover `S^3`. QED

## Theorem 2 (a)

Suppose there is such an `E` and (a) holds. Let `N = TS^3/RX` be the normal bundle and `L = E/RX` the invariant line field in it. `S^3` is simply connected, so `L` can be oriented; let `u` be its positive unit section. `phi_0` is the identity, so the flow keeps the orientation, and `D phi_t u(x) = b_t(x) u(phi_t(x))` with `b_t > 0`. By (a) `log b_t` is a bounded cocycle over a minimal flow. So by the theorem of Gottschalk and Hedlund there is a continuous function `g` on `S^3` with `log b_t(x) = g(phi_t(x)) - g(x)`, and `w = e^g u` is a continuous section of `L` without zeros that the flow leaves invariant.

*The function `g`, directly for flows.* The flow `(x,r) -> (phi_t(x), r + log b_t(x))` on `S^3 x R` has bounded orbits, so it has a compact minimal set `K`. `K` lies over all of `S^3`, because `phi_t` is minimal. A vertical shift of `K` by an amount other than 0 is again a minimal set. If it met `K`, it would be equal to `K`, and then so would all its multiples, but `K` is bounded. So `K` has exactly one point over each `x`, and it is the graph of a continuous function `g`.

*Proof.*
0. *Complete strips.* Let W be the lift of w to E orthogonal to X, continuous. Integral curves c of W exist for all s. As w is invariant,
   D phi_t W = W + a X with |a| <= C|t|. A path (s, t) in the surface phi_t(c(s)) has the velocity s'(W + aX) + t'X. The part across X shows |s'| <= C (speed), and then
   |t'| <= C (1 + |t|) (speed). So on a path of finite length s and t stay bounded, and the surface is a complete strip R x R. **This is where the bound on b_t is used.**
   Let Z be smooth and transverse to E. Then (s,h,t) -> phi_t(Z-flow for the time h from c(s)) is a C^1 local diffeomorphism near h = 0 over compact s-intervals. In
   this tube E is dh/ds = g(s,h), g continuous and independent of t, and surfaces tangent to E are graphs of solutions h(s).
1. *No crossing.* The leaf of p: highest solution forwards, lowest backwards. The flow keeps this rule and the parameter s. Suppose h_p < h_q at s1 and h_p > h_q at
   s2 > s1. Take a meeting point in between. Both forwards there: both follow the same highest curve, against s2. Both backwards: against s1. p forwards, q backwards: before it q is
   lowest, against s1. p backwards, q forwards: after it q is highest, against s2. A strict crossing survives small changes, so limits of leaves don't cross either. Take
   all these leaves and their limits.
2. *Order.* A pointed leaf is a leaf with a base point. Let J be a short piece of a Z-orbit and T(J) the set of pointed leaves with base point in J, ordered by height, and for the same
   base point by who is above where they first part. By 1 this is an order, closed, and kept when base points move along the leaves. T(J) is compact and metrizable.
3. *No gaps.* Between two different pointed leaves there is, where they differ, a point strictly between them, and a leaf through it. By 1 it stays between them back to J. So T(J) is an interval.
4. *A true foliation.* So the space M^ of all pointed leaves is a closed 3-manifold with charts (s,t,tau), and tau = const is a C^0 foliation with C^1 leaves. The map M^ -> S^3 to the base
   point is onto, and its point inverses are points or closed intervals. So M^ is simply connected (Smale 1957), hence S^3.
5. *Novikov.* M^ has a compact leaf. Its image in S^3 is compact, invariant and a C^1 surface, so not everything. Contradiction. QED

## Theorem 2 (b)

Let `b_t` go to 0 uniformly for `t -> +oo`; in the other case reverse the time.

*Proof.* Say b_t <= C e^(-kt) for t > 0 (uniform convergence to 0 gives this). *Integral curves across the flow are unique.* Otherwise two of them part at a point p, and in a small disc across the flow
the region U between them is filled by integral curves from p (Kneser). All of them shrink along the flow. So the holonomy along the orbit of p is defined on all of U for all t > 0, because every point of U is joined
to p by an integral curve whose length only shrinks, up to a constant; and the diameters of the images go to 0. Take a small closed disc B in U. By minimality an inner point of B comes back very close to itself at a late time, when the image of B is
smaller than the distance from this point to the edge of B. So B is mapped into its own interior. Brouwer gives a closed
orbit. Contradiction. So E is tangent to a true foliation, and Novikov gives a compact invariant leaf, as before. QED

*Remark.* (b) is also a special case of Theorem 1: where the integral curves across the flow are unique, so are the complete leaves.

## The corollary

Let `B` be the set of points with a normal vector `v`, not 0, for which `|D phi_t v|` stays bounded for all `t`.

*Not empty.* Otherwise the normal bundle splits into a uniformly contracted and a uniformly expanded part (Sacker and Sell, Selgrade, Mane), into two lines because the area across the flow is preserved. The contracted line contradicts Theorem 2 (b).

*Meagre.* `B` is the union of the closed sets `B_n` of points with a unit normal vector `v` such that `|D phi_t v| <= n` for all `t`. If `B` is not meagre, some `B_n` contains an open set, and by minimality `B_m = S^3` for some `m`.

1. If at some point all normal vectors are bounded, then `D phi_t` is bounded on the normal bundle there, and so are the inverses, because area is preserved. By continuity this holds uniformly on the closure of the orbit, that is, on `S^3`. The flow is then uniformly quasiconformal across the orbits. For `C^infinity` minimal flows this happens only on the three-torus (Nakayama and Noda 2005, as quoted by Nakayama, Pacific J. Math. 229 (2007), p. 470). Contradiction.
2. Otherwise there is exactly one bounded direction at each point. It is invariant, and it is continuous, because the unit vectors with bound `m` form a closed set. The stretching along it is at most `m`, and at least `1/m`, since the same bound holds backwards from the image point. This contradicts Theorem 2 (a). QED
