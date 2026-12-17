---
rg: 2
id: infinite-routes-merge-in-scale-invariant-networks-proof
kind: route
title: "Colour the points by the end of their infinite route: by Lebesgue's density theorem the colour is almost constant at small scales, by scale invariance at all scales"
target: infinite-routes-merge-in-scale-invariant-networks
requires: []
---

**Notation.** `Ξ` is the union of Poisson samples `Ξ(λ)`, `λ > 0`, independent of the network. `E_r` is Aldous's `E(∞,r)`: the points on routes between points of `Ξ` at distance more than `r` from both ends. Its mean length per unit area is `p(1)/r`, and it is almost surely a function of the network alone (Proposition 21 of the paper), so it does not change if a few independent points with a density are added to `Ξ`. Compatibility: two routes that meet in two points agree between them. We assume the unique singly infinite geodesics property.

## 1. Infinite routes

Let `z` be a fixed point, or a random one with a density that is independent of the network and of `Ξ`. By Aldous's Proposition 24, in the form (48), and scaling, for each `s` there is almost surely a `B` such that all routes from `z` to points of `Ξ` outside `B(z,B)` leave the disc `B(z,s)` for the first time in the same point. By compatibility they agree up to this point. So there is exactly one infinite path `ρ_z` from `z` with the property: *each finite initial part of `ρ_z` is an initial part of `R(z,ξ)` for all `ξ ∈ Ξ` that are far enough away.* It is unbounded, since for every `s` it passes through that point of the circle of radius `s` about `z`.

**1.1.** *If `ρ_z` and `ρ_w` have a point `q` in common, then they agree from `q` on.* For all far `ξ ∈ Ξ` both `R(z,ξ)` and `R(w,ξ)` contain `q` and `ξ`. So they agree from `q` to `ξ`. Let `ξ` go to infinity.

We write `z ~ w` if `ρ_z` and `ρ_w` meet. By 1.1 this is an equivalence relation, and it means that they have a common tail. So (49) says that `0 ~ e` almost surely.

**1.2.** *Let `z_1, z_2, ...` be independent and uniform in `B(0,1)`, independent of the network and of `Ξ`. The number `m` of classes among them has mean at most `4π p(1)`.* This is Aldous's (end of Section 7.2 of the paper, with the bound `4p(1)`); here is a short proof with a weaker constant. Let `s > 1`. The paths from points of different classes are disjoint, and each contains a piece that crosses from distance `s` to distance `2s` of the origin. This piece is part of a route from some `z_i` to a point `ξ` far away, so it lies in `E_(s-1)`, formed with the `z_i` in the sample. For the first `j` of the points `z_i` this has the same length as before. So the number `m_j` of classes among them satisfies `s E m_j ≤ 4π s^2 p(1)/(s-1)`. Let `s -> ∞` and then `j -> ∞`.

## 2. Part 1: one class

Now let `(z,w) -> R(z,w)` be jointly measurable, also in the randomness. The law of this random function, up to null sets of pairs, is given by its finite-dimensional laws, so it is invariant under translations, rotations and scalings. The path `ρ_z` is defined for almost all `z` and is measurable in `z`, as a limit of `R(z,ξ_n)` along an enumeration of points of `Ξ` with `|ξ_n| -> ∞`. So the relation `~` is measurable.

**2.1.** *Almost surely almost every point lies in a class of positive area.* Fix the network and `Ξ`, and suppose that a set of positive area in `B(0,1)` consists of points whose classes have area 0. Then infinitely many of the `z_i` lie in this set, and almost surely no two of these are equivalent, by Fubini. This contradicts 1.2. By scaling the same holds in every disc.

So up to a null set the plane is a union of countably many classes, which are measurable sets.

**2.2.** For a point `z` let `D_r(z)` be the fraction of the area of `B(z,r)` that belongs to the class of `z`. By Lebesgue's density theorem, applied to each of the countably many classes, almost surely `D_r(z) -> 1` as `r -> 0` for almost every `z`. So it holds almost surely for almost every fixed `z`, by Fubini, and then for `z = 0`, by translation invariance.

By scale invariance the law of `D_r(0)` does not depend on `r`. (By the law of large numbers `D_r(0)` is the limit of the share of points `w ~ 0` among independent uniform points `w` of `B(0,r)`. So its law is given by the routes between countably many sampled points, and these are covered by the axioms. This is where the class of 0 has to be a measurable set. Scaling also changes the rate of `Ξ`, but `ρ_z` and `~` depend only on the union over all `λ`.) A family of variables with one common law that tends to 1 almost surely is equal to 1 almost surely. So `D_r(0) = 1` almost surely, for each `r`.

By invariance under rotations and scalings `P(0 ~ w)` is the same number `c` for all `w ≠ 0`. By Fubini `c = E D_1(0) = 1`. So `0 ~ e` almost surely. This is (49). QED

## 3. Part 2: one radius

Assume (49). Then almost surely all `ρ_z`, `z ∈ Ξ`, are equivalent. (What holds almost surely for two independent points with a density holds for all pairs of points of `Ξ`, by the Mecke formula.) As `E_1` has finite length in bounded sets, there is `s ∈ (2,3)` such that the circle of radius `s` about 0 meets `E_1` in a finite set `P`. Let `z ∈ Ξ ∩ B(0,1)`. The point in which `ρ_z` leaves `B(0,s)` for the first time has distance more than 1 from `z`, and it lies on routes from `z` to points `ξ` far away. So it is in `P`. By 1.1 two paths `ρ_z`, `ρ_w` with the same point in `P` agree from there on. So after the circle there are at most `|P|` different paths. By (49) any two of them meet, and by 1.1 they agree from then on. So outside of some finite radius all of them coincide. QED
