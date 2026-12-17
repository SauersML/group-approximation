---
rg: 2
id: gem-recipes-with-few-numbers-always-settle
kind: claim
title: A recipe that never increases distances, apart from finitely many numbers it reads off, has almost unchanged points in every infinite world, so a proof by Brouwer needs a recipe that can drive two lists apart
distinct_from:
  gem-one-parent-or-no-labels-is-not-enough: "That gives explicit matrix lists on which one fair comparison fails with one parent. This says for every recipe of a whole class that it cannot separate finite matrices from infinite ones."
  gem-hotel-proof-with-a-fixed-point: "That is a proof with a fixed point that works. This says which simpler recipes cannot work."
---
**Status.** Complete proof below, half a page. A second AI agent has read the statement and its proof and found them correct (see `research-reviews/`); the section "Where the border is" describes and does not prove, and is not part of that verdict.

**Why.** Several versions of the hotel proof have the form: a recipe turns a list of matrices into a list; finite size gives a list that comes back unchanged (Brouwer); such a list is impossible. In an infinite algebra with a trace, where every group lives without errors, there must then be no unchanged list, and not even an almost
unchanged one if the estimates have room. This page says for which recipes there always is one. Such a recipe cannot be the heart of a proof.

## Statement

Let `C` be a nonempty bounded closed convex set in a Banach space, `D` a compact convex set in `R^N`, and `t: C -> D` continuous. For `s` in `D` let `F_s: C -> C` be maps with

    |F_s(x) - F_s(y)| <= |x - y|   for all x, y in C,

such that `s -> F_s(x)` is continuous for each `x`. Then the recipe `T(x) = F_(t(x))(x)` satisfies

    inf over x in C of |T(x) - x| = 0.

*In words.* The recipe may read off `N` numbers from `x`, in any continuous way, and then do anything with `x` that does not increase distances. `N` is fixed, and the dimension of the space may be infinite.

## Proof

Fix `x_0` in `C` and `0 < e < 1`. The map `x -> (1-e) F_s(x) + e x_0` sends `C` to `C` and shrinks distances by the factor `1-e`. So it has exactly one fixed point `x_s` in `C`.

*`x_s` depends continuously on `s`.* From the two fixed point equations
`|x_s - x_r| <= (1-e)|F_s(x_s) - F_s(x_r)| + (1-e)|F_s(x_r) - F_r(x_r)| <= (1-e)|x_s - x_r| + |F_s(x_r) - F_r(x_r)|`. So `|x_s - x_r| <= |F_s(x_r) - F_r(x_r)|/e`, which tends to `0` for `s -> r`.

*Brouwer, but only in `R^N`.* The map `s -> t(x_s)` from `D` to `D` is continuous. So `s = t(x_s)` for some `s`. For `x = x_s` we get `T(x) = F_s(x)` and `x = (1-e) T(x) + e x_0`. Hence `|T(x) - x| = e |T(x) - x_0| <= e diam(C)`. As `e` was arbitrary, the claim follows. QED

## What it closes

Let `M` be the von Neumann algebra of a countable group `G` with its trace, cut so that a given central involution is `-1`. Take for `C`
- the unit ball of `M` for the operator norm, or the bounded lists of a fixed length, with the distance `|x| = trace(x* x)^(1/2)`; or
- the forms of full symmetric lists, `Q(r) = sum |<u,r>|^2`, with the trace norm.

In both cases `C` is bounded, closed and convex. The following steps do not increase distances, and they may be combined as long as the result stays in `C`: moves `x -> g x g^-1`, multiplication by group elements or by other fixed elements of norm at most `1`, averages and mixtures over finitely many of these, adding a fixed term. The weights in them may depend
continuously on finitely many traces such as `trace(x g x* k)`.
- So **no proof can rest on a recipe made of these steps alone**, whatever the group. If all its other estimates hold in `M`, it would also exclude `M`.
- *One parent.* Suppose that the new list is a mixture of moved copies of the old one, each member multiplied by a switch or by another fixed unitary. It is full again, the recipe is linear in the forms, and it does not increase the trace norm. So one parent is not enough here, for any group and any comparison with room for a small error.
  *Not covered:* averages of lists. They are no longer full, and the filler `sqrt(1 - D)`, `D = sum u u*`, that repairs this depends on the list in a way that can increase distances.
- *Two parents.* The list of all products `v_1 v_2` has a form that is quadratic in the form of the list, and distances can grow by the factor `2`. The known proofs use two parents or more, so they pass this test.

**Where the border is.** The step that reads off numbers may be expanding, but it may use only a number `N` of them that is fixed before the size of the matrices. Heights or generations are `log d` numbers and more, so they are outside the statement as soon as the recipe reacts to them in an expanding way. Shifting them (`j -> j+1`)
does not increase distances, so it is inside. In `M` the almost unchanged lists found here then have their weight spread over very many generations.

## Attempts

- **A recipe for a single element `x` in place of a list,** with a polynomial `f(x)` whose coefficients are group elements, that maps the unit ball to itself and has no almost fixed point in `M` for any trace with `c = -1`. This would be a proof on a napkin: Brouwer, then one inequality. *State:* by the theorem `f` must be able to increase
  distances, and the natural way is to multiply `x` by moved copies of itself. We tried `f(x) = m(x_1, x_2, x_3) x_4'`, where `x_i` are the copies of `x` in three rooms, `x_4'` is a switch in a fourth room and `m(a,b,c) = (a + b + c - abc)/2` is the majority vote. *Where it breaks:* it has the fixed point `x = 0`. With a correction that keeps `|x| = 1` one gets a majority vote over an endless
  tree of switches; we found no reason why this should be impossible in `M`, and a limit of votes started far away looks like a solution there.
- **What would revive it.** A polynomial recipe for boundedly many elements for which "unchanged" contradicts the fair comparison of `gem-hotel-proof-with-a-fixed-point`. There the lists have about `d^2` members, and we do not know whether a bounded number of elements can do the same.
