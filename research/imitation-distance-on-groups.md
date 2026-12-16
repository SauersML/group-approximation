---
rg: 2
id: imitation-distance-on-groups
kind: claim
title: "The imitation distance on countable groups: all sofic groups are one point, groups without nontrivial sofic quotients form a complete space without curves, and every separable metric space occurs up to any error"
distinct_from:
  imitation-order-carries-the-sofic-radical: "That defines the share c(G|H) and proves its product rule, which is the triangle inequality used here. This studies the resulting metric space."
  every-number-from-0-to-1-is-an-imitation-share: "That shows which numbers are shares of two groups. This shows which metric spaces occur among many groups, and which cannot."
---

Notation as in `imitation-order-carries-the-sofic-radical`: `c(G|H)` is the best share with which `G` is imitated with labels in `H`, and `Rad(G)` is the sofic radical. All groups are countable. Put

`d(G, H) = max( -log c(G|H), -log c(H|G) )`, a number from `0` to `infinity`.

By the product rule `c(G|K) >= c(G|H) c(H|K)`, `d` satisfies the triangle inequality. So the classes of groups at distance `0` from each other form a metric space in which the value `infinity` is allowed. A group with `Rad(G) = G` is a group such that every homomorphism from it to a sofic group is trivial; simple nonsofic groups are examples. Let `P` be the set of these groups. A *piece* of the multiplication table of a group is a finite subset with those products that stay in it. A piece *occurs* in a group if there is an injective map from it to the group that keeps these products.

**Theorem.**
1. *One point.* All sofic groups, so all finite and all amenable groups, are at distance `0` from each other and at distance `infinity` from every other group.
2. *Nearly perfect is perfect on small pieces.* Let `n >= 2`. If `c(G|H) > 1 - 2/(n(n-1))`, then every piece with `n` elements of the multiplication table of `Rad(G)` occurs in `Rad(H)`.
3. *A formula.* For a finite subset `F` of a group with `1` in `F`, let `v_F(H)` be the best number `v` such that some random map `f : F -> Rad(H)` satisfies `f(x) f(y) = f(xy)` whenever `x, y, xy` are in `F`, and `f(x) != 1` with probability at least `v` for each `x != 1` in `F`. For fixed `F` only finitely many values `v_F(H)` occur, and they are rational. If `G` is in `P`, then `c(G|H)` is the infimum of `v_F(H)` over the finite subsets `F` of `G`.
4. *No curves.* For every `F` there is `delta > 0` such that `d(H, K) < delta` implies `v_F(H) = v_F(K)`. So if `H` and `K` lie in a connected set of groups, or can be joined by chains of groups with arbitrarily small steps, then `Rad(H)` and `Rad(K)` have the same finite pieces in their tables. If moreover `H` and `K` are in `P`, then `d(H, K) = 0`.
5. *Distance zero.* Two groups in `P` are at distance `0` if and only if they have the same finite pieces in their tables, that is, the same universal theory.
6. *Complete.* `P` is complete: every Cauchy sequence in `P` converges to a group in `P`.
7. *Every landscape.* Let `X` be a separable metric space.
   - For every `eps > 0` there is a map from `X` to the finitely generated groups that changes no distance by more than `eps`.
   - If `X` is finite, or if its distances `!= 0` are bounded from below, or if `X` is ultrametric, there is a map from `X` to the finitely generated groups that preserves all distances exactly.
   - There is no map to `P` that preserves distances from an interval with more than one point, or from the rational numbers with the usual distance.
   - All the finitely generated groups used here are at distance `0` from groups in `P`.
8. *Large.* There are continuum many finitely generated groups with distance exactly `log 2` between any two, and continuum many with distance `infinity` between any two.

**In plain words.** The question "how well can one group imitate another?" turns the groups into points of a space. Seen from afar, this space contains every landscape. Seen from nearby, its part `P` is dust: for any two different points there is a step size so small that no walk with such steps leads from one to the other.

**Example.** The plane, the hyperbolic plane and every finite road map have copies made of finitely generated groups with an error of at most `eps` in every distance. The field of `p`-adic numbers has a copy without any error.

**What is not known.** Whether the space of all countable groups is complete; whether it contains a curve at all (`some-curve-of-groups-exists`); and whether every group in `P` is at distance `0` from a finitely generated group.

**What is known.** The strong relation `c(G|H) = 1` is the relative soficity of Ji, Ogle and Ramsey (see the required claim). A different order on finitely generated groups, by limits of marked groups, is studied by Bartholdi and Erschler, https://arxiv.org/abs/1301.4669. That every separable metric space lies in the space of bounded sequences up to a shift is due to Frechet and Kuratowski. A theorem of the same form for another space is in R. Fukano, https://arxiv.org/abs/2610.24279: every metric space lies isometrically in the class of all metric spaces with the Gromov-Hausdorff distance. We found no earlier version of the Theorem (web searches on 2026-12-16, listed in the review). This is not a claim of priority.

**It rests on** the group `D` of Sandhu and Thom (https://arxiv.org/abs/2610.24836) for parts 7 and 8. Parts 1 to 6 need no recent result, but they say something only because nonsofic groups exist; otherwise the space is one point.
