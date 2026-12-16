---
rg: 2
id: countable-groups-on-infinite-surfaces-with-a-hole-proof
kind: route
title: "Turn the circle order into arcs, take the cone, and glue one half-plane with a handle to each arc"
target: countable-groups-on-infinite-surfaces-with-a-hole
requires: []
---

Conventions as in the claim. All homeomorphisms of surfaces preserve the orientation. A *half-plane* is a surface homeomorphic to `{(x,y) : y >= 0}`; its boundary is one line. A family of subsets is *locally finite* if every compact set meets only finitely many of them.

## 1. From a circular order to a plane

Let `G` be countable and circularly orderable, and fix a circular order on `G` that left multiplication preserves. Let `Lambda = G x N` with the circular order in which each `g` is replaced by a sequence `(g,0) < (g,1) < ...`; `G` acts on `Lambda` by `g(h,n) = (gh,n)`. This action preserves the circular order, and it is free: only `g = 1` fixes a point of `Lambda`.

*With a fixed arc.* If `G` is even left-orderable, we take the linear order on `Lambda = G x N` (lexicographic), and add one point `*` that closes it to a circle and is fixed by `G`. So in this case `G` acts on the circularly ordered set `Lambda u {*}`.

Write `M` for `Lambda` or `Lambda u {*}`.

**Arcs.** Choose numbers `w_m > 0`, `m in M`, with sum `2 pi`. Fix `m_0 in M`. The circular order gives a linear order on `M` with first element `m_0`. Let `J_m` be the open arc of the circle from angle `sum_(m' < m) w_(m')` to angle `sum_(m' <= m) w_(m')`. These arcs are disjoint, they lie on the circle in the circular order of `M`, and their total length is `2 pi`. So the complement `E` of their union `U` is closed of measure zero, and `U` is dense.

For `g in G` let `g` map `J_m` onto `J_(gm)` by the affine map that preserves the orientation. This is a bijection of `U` that preserves the circular order. A bijection between dense open subsets of the circle that preserves the circular order extends in exactly one way to an orientation-preserving homeomorphism of the circle (it is monotone with dense image). Because the extension is unique, `G` acts on the circle by homeomorphisms.

**Cone.** Let `D` be the closed unit disc, and let `g(r e^(i t)) = r e^(i g(t))`. This is an action of `G` on `D` by homeomorphisms that fix the centre `0`. Put `W = D - E`. Its boundary consists of the open arcs `J_m`.

**Half-planes.** Let `Y` be the closed half-plane, and fix a homeomorphism `j : (0,1) -> dY`. Glue one copy `Y_m = {m} x Y` of `Y` to `W` along each `J_m`: identify `J_m` with `(0,1)` by the affine map and then with `dY` by `j` (reflect `Y` if necessary, once for all `m`, so that the result is oriented). Call the result `X`. Let `g` map `Y_m` to `Y_(gm)` by `(m,y) -> (gm,y)`. This agrees with the action on the arcs, because `g : J_m -> J_(gm)` is affine. So `G` acts on `X` by homeomorphisms.

**`X` is a plane.** `W` is star-shaped with centre `0`, so it is simply connected. `X` is obtained from `W` by gluing half-planes along lines, so it is simply connected too. It is a second countable surface without boundary, and it is not compact. So `X` is homeomorphic to the plane.

**The points.** Fix a point `p` in the interior of `Y` and a closed disc `B` around `p` in the interior of `Y`. Let `p_m` and `B_m` be their copies in `Y_m`. Then

- (a) `g(p_m) = p_(gm)` and `g(B_m) = B_(gm)`, and in the coordinate `y in Y` the map `g : B_m -> B_(gm)` is the identity;
- (b) the discs `B_m` form a locally finite family: every point of `W` has a neighbourhood in `X` that consists of points of `W` and of points of the half-planes outside the discs, and every point of `Y_m` has a neighbourhood that meets at most the disc `B_m`;
- (c) `0` is fixed by `G` and lies in no `B_m`.

**With a fixed arc.** If `M = Lambda u {*}`, then every `g` maps `J_*` to itself by the affine map, so it is the identity on `J_*` and on `Y_*`. Let `P = X - int(Y_*)`. The boundary of `Y_*` is a closed subset of `X` and a line. By the Schoenflies theorem in the sphere `X u {oo}` the two sides of this line are half-planes. So `P` is a half-plane, `G` acts on `P`, and `G` fixes the boundary line of `P` pointwise.

## 2. Handles, punctures or Cantor sets

Let `F` be one of the following surfaces, each with one boundary circle:

- `F_h`, a torus minus an open disc;
- `F_p`, a closed disc minus an interior point;
- `F_C`, a closed disc minus a Cantor set in its interior.

Choose a homeomorphism from `dF` to `dB` that fits the orientations. Replace each `B_m`, `m in Lambda`, by a copy `F_m = {m} x F`. By (a) the group `G` acts on the new surface, by `(m,z) -> (gm,z)` on the copies of `F`. Do this in `X` and in `P`, and call the results `X^F` and `P^F`.

**Lemma 1.** *Up to homeomorphism `P^F` depends only on `F`: it is a half-plane in which infinitely many discs `B_1, B_2, ...`, disjoint, locally finite and in the interior, are replaced by copies of `F`. In the same way `X^F` is the plane in which such discs are replaced, and `X^F - {0}` is this surface minus one point.*

*Proof.* Let `Q` and `Q'` be two infinite closed discrete subsets of the interior of a half-plane `P`. We find a homeomorphism of `P` that maps `Q` onto `Q'`. Exhaust `P` by closed half-discs `D_1 < D_2 < ...` (closed discs that meet `dP` in an arc), each in the interior of the next one relative to `P`, with no point of `Q` on their frontiers; and by `D'_1 < D'_2 < ...` in the same way for `Q'`. We may assume that `D_k` contains as many points of `Q` as `D'_k` contains of `Q'`: go through `k = 1, 2, ...`, and enlarge the one with fewer points by thin neighbourhoods of arcs that lead to further points; later half-discs are chosen to contain the enlarged ones. The closure of `D_k - D_(k-1)` is a disc. So we can extend the homeomorphism step by step, from `D_(k-1) -> D'_(k-1)` to `D_k -> D'_k`, such that points of `Q` go to points of `Q'`. The union is the homeomorphism that we want. Small discs around the points can be mapped to small discs around the points. The given discs `B_m` lie in disjoint larger discs that are still locally finite, so they can first be shrunk inside these. For the plane the proof is the same with discs in place of half-discs; then the closure of `D_k - D_(k-1)` is an annulus, and the extension step works in the same way. If a point `0` is marked, it is put into the first disc and mapped to the marked point. Finally, all copies of `F` are glued in with the same orientation. So on the boundary circles we get orientation-preserving homeomorphisms `dF -> dF`; they are isotopic to the identity, hence they extend to `F`. QED

**Lemma 2.** *Every big surface `S` contains, for some `F` in the list, a closed subset homeomorphic to `P^F` that is disjoint from `dS` and whose boundary line is a closed subset of `S`.*

*Proof.* *Step 1: an end `e` and the type of `F`.* Fix an exhaustion of `S` by compact subsurfaces. For an end `e` of `S` let `U_1 > U_2 > ...` be the components of the complements of these subsurfaces that belong to `e`. They are connected, and every compact set is disjoint from all but finitely many `U_k`. For large `k` the set `U_k` does not meet `dS`. We choose the exhaustion such that each `U_k` has one frontier circle `c_k` and the pieces `V_k = U_k - U_(k+1)` are connected.

- If `S` has infinite genus, then, as the space of ends is compact, there is an end `e` such that every `U_k` has infinite genus. We leave out some of the `U_k`, so that every piece `V_k` has positive genus. Take `F = F_h`.
- If `S` has finite genus and infinitely many isolated ends, let `e` be a limit of isolated ends. An isolated end of a surface of finite genus with compact boundary has a neighbourhood that is a disc minus a point. Take `F = F_p`.
- Otherwise `S` has finite genus and finitely many isolated ends. Its space of ends is infinite, since `S` has infinite type and its boundary is compact. Without the isolated ends it is a nonempty compact metrizable totally disconnected space without isolated points, so it is a Cantor set. Let `e` be one of its points. For large `k` the set `U_k` has genus 0, and its ends form a Cantor set. Take `F = F_C`.

*Step 2: a ray and whiskers.* Let `rho` be a properly embedded ray in `S - dS` that goes to `e`, crosses each circle `c_k` exactly once and so meets `V_k` in one arc from `c_k` to `c_(k+1)`: join these circles one after the other inside the connected pieces. Choose, one after the other for `i = 1, 2, ...`, a number `k_i`, a closed subset `F_i` of `S`, homeomorphic to `F`, and an arc `alpha_i` such that

- `U_(k_i)` is disjoint from `dS`, from `alpha_j` and from `F_j` for `j < i`, and `k_i >= i`;
- `F_i` lies in `U_(k_i) - rho`;
- `alpha_i` lies in `U_(k_i)`, starts on `dF_i`, ends on `rho`, and has no other point in `F_i u rho`.

This is possible. Each `F_j` can be chosen such that it does not contain `e` among its ends, so it is disjoint from `U_k` for large `k`, and so is `alpha_j`. Next, `U_k - rho` contains a copy of `F`. For `F_h`: the piece `V_k` has positive genus, and cutting a surface along an arc that joins two different boundary circles does not change the genus; so `V_k - rho` contains a one-holed torus. For `F_p` and `F_C`: some end `e' != e` of `S`, isolated for `F_p` and not isolated for `F_C`, is an end of `U_k`, and since `rho` goes to `e` only, `e'` has neighbourhoods disjoint from `rho`. In the case `F_p` one of them is a copy of `F_p`. In the case `F_C` one of them is a subsurface of genus 0 with one boundary circle whose ends form a Cantor set, and by the classification of surfaces it is a copy of `F_C`. Finally `U_(k_i)` is connected and contains a point of `rho`; an embedded path in it from `F_i` to `rho`, cut at the last point in `F_i` and then at the first point on `rho`, is the arc `alpha_i`.

*Step 3.* The family of all `F_i u alpha_i` is locally finite. Let `P'` be the union of all `F_i` with a thin closed neighbourhood of `rho u alpha_1 u alpha_2 u ...` and of the circles `dF_i`. If each `F_i` is replaced by a disc, `P'` becomes a closed neighbourhood of a properly embedded ray with disjoint whiskers, which is a half-plane. So `P'` is homeomorphic to `P^F` by Lemma 1, and its boundary is one line, closed in `S`. QED

## 3. Proof of the theorem

**Part 1.** Let `G` be countable and left-orderable, `S` big. By Lemma 2 we may regard `P^F` as a closed subset of `S`. The group `G` acts on `P^F` and fixes its boundary line pointwise. We let `G` act as the identity on the rest of `S`. This is an action by homeomorphisms that fix `dS` pointwise.

Let `1 != g in G`, and suppose that `g` is isotopic to the identity. Take any `m in Lambda`; then `gm != m`, and `g` maps `F_m` to the disjoint set `F_(gm)`.

- If `F = F_p` or `F_C`, then `g` moves an end of `F_m` to an end of `F_(gm)`. But a homeomorphism isotopic to the identity acts trivially on the space of ends. Contradiction.
- If `F = F_h`, let `a` and `b` be simple closed curves in `F` that cross once. Then `g` maps the curve `a_m` in `F_m` to the curve `a_(gm)` in `F_(gm)`. So these two curves are homologous in `S`. But the intersection number with `b_m` is `+1` or `-1` for `a_m`, and `0` for `a_(gm)`. Contradiction.

So `G -> Map(S)` is injective.

**Part 2.** One direction is part 1. For the other, `Map(S)` is left-orderable by Proposition 33 of Feller, Hubbard and Turner (arXiv:2308.06214v2): it applies to every connected oriented surface, of finite or infinite type, with a compact boundary circle whose Dehn twist is not trivial, and this twist is not trivial since `S` is neither a disc nor an annulus nor a disc minus a point. Subgroups of left-orderable groups are left-orderable.

**Parts 3 and 4.** Let `G` be countable and circularly orderable. By section 1 with `M = Lambda` it acts on `X^F` with the fixed point `0`. By Lemma 1, `X^F` with `F = F_h` is a plane with infinitely many handles that leave every compact set. It has one end and infinite genus, so it is `L`, and `X^F - {0}` is `L*`. For `F = F_p` the surface `X^F` is the plane minus an infinite closed discrete set, that is, the plane minus the integers. The argument of part 1 shows in both cases that no `g != 1` is isotopic to the identity (in `L*` use the same curves and their intersection numbers). So `G` lives on `L*` and on the plane minus the integers.

Conversely, the puncture is the only planar end of `L*`, so every mapping class fixes it, and it is an isolated end with a neighbourhood that is a disc minus a point. The mapping classes that fix such an end form a circularly orderable group: Corollary 35 of Feller, Hubbard and Turner; it follows from the action on a circle in Bavard and Walker, arXiv:1806.10272, Lemma 5.5.1. Subgroups of circularly orderable groups are circularly orderable. QED

## Remark: where each kind of order comes from

A hole can be seen from inside the surface as a circle of directions with a marked point on it, and a mapping class cannot turn this circle. This gives an action on a line. A puncture gives the circle without the marked point. The construction above goes back: from the order it builds the directions, and at the end of each direction it leaves room for a handle.
