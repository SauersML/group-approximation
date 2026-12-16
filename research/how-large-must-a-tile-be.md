---
rg: 2
id: how-large-must-a-tile-be
kind: claim
root: true
title: In every finitely generated group, any m elements lie in a tile whose size is bounded in terms of m
distinct_from:
  every-group-is-monotileable: that asks whether every finite set lies in some finite tile; this asks for a bound that depends only on the number of elements, not on the set.
artifacts:
  - research/artifacts/tree-lattices/clock-of-eight.svg
---

**OPEN. It is stated as a claim; we do not know whether it is true.**

A finite subset `T` of a group is a *tile* if translates of `T` cover the group without overlap. Let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile with at most `N` elements, and `∞` if there is no such `N`. So `f_G(m)` says how much one has to add to a set of `m` elements, however scattered, before it tiles.

**A surprise.** The simplest infinite group is among the most expensive ones. In a free group of rank at least 2, two extra elements are always enough. In the integers each new element can double the size of the tile (proved up to five elements, and for any number given a conjecture on tiles of the integers).

**The question.** Is `f_G(m)` finite for every finitely generated group `G` and every `m`? How fast does it grow?

A positive answer would show that every group is monotileable, an open question of Chou (1980) and Weiss (2001), see `every-group-is-monotileable`. A negative answer need not contradict it: a group may have tiles around all finite sets, but no bound.

![Four hours that force the whole clock](artifacts/tree-lattices/clock-of-eight.svg)

## What is known here

| Groups | Size of a tile around `m` elements | Page |
|---|---|---|
| groups of general type on a hyperbolic space in which every nontrivial element moves generic limit points, for instance free groups of rank at least 2 | at most `m + 2` | `general-type-hyperbolic-actions-are-monotileable`, from its proof |
| groups with an acylindrically hyperbolic quotient, for instance `K × F_2` for any group `K` whatsoever | at most `2m^2`; at least `κ m^2` if the kernel is infinite and abelian | `groups-with-hyperbolic-quotients-have-cheap-tiles` |
| groups acting faithfully on a rooted tree with at most `q` children per vertex; all finitely generated linear groups | at most `q^{m−1}` | `tiles-of-bounded-size-in-rooted-tree-groups` |
| the integers | at most `2^{m−1}`; sharp for `m ≤ 5`, and for all `m` given the Coven–Meyerowitz conjecture, which a preprint of September 2026 claims to prove | `integers-need-exponentially-large-tiles` |
| Prüfer group `Z(p^∞)` | exactly `p^{m−1}` | `tile-sizes-in-abelian-groups` |
| the lamplighter group over a free group, `Z/2 ≀ F_2` (finitely generated) | quadratic: between `κ m^2` and `2m^2` | `groups-with-hyperbolic-quotients-have-cheap-tiles` |
| the lamplighter group `Z/2 ≀ Z` | at most `2^{m−1}`, at least `κ m^2`; for large balls more than `m^{1.15}` | `tiles-of-bounded-size-in-rooted-tree-groups`, `groups-with-hyperbolic-quotients-have-cheap-tiles`, `lamplighter-tiles-are-much-larger-than-balls` |
| vector spaces over the field with `p` elements | quadratic: at least `κ m^2`, at most `1 + (p−1)m(m−1)/2` | `tile-cost-gap-for-torsion-abelian-groups` |
| infinite torsion abelian groups | polynomial (at least quadratic), exponential or infinite, and nothing in between; which one is read off from the orders of the elements | `tile-cost-gap-for-torsion-abelian-groups` |
| direct sum of `Z/q` over all primes `q` (not finitely generated) | no bound, already for `m = 2` | `tile-sizes-in-abelian-groups` |

So very different kinds of behaviour occur: linear, quadratic, exponential (in the integers given the conjecture), and no bound at all. Free directions make tiles cheap: the integers cost `2^{m−1}`, given the conjecture, but `Z × F_2` costs at most `2m^2`.

## Questions

1. Is there a finitely generated group with `f_G(2) = ∞`? In abelian groups this happens exactly if elements of infinitely many prime orders exist, but those groups are not finitely generated.
2. We know linear, quadratic and exponential cost. Does any other growth occur, for instance `m^{3/2}` or `m^3`? Which groups have `f_G(m) ≤ m + C`? Is there a group whose cost lies between all polynomials and all exponential functions? No torsion abelian group is of this kind (`tile-cost-gap-for-torsion-abelian-groups`).
3. Balls instead of arbitrary sets: in which groups is the smallest tile around the ball of radius `n` at most a constant times larger than the ball? True in free groups. False in the lamplighter group `Z/2 ≀ Z`, where every such tile is exponentially larger (`lamplighter-tiles-are-much-larger-than-balls`). What about the other groups of exponential growth?

## Attempts

1. **Sharpness in the integers without the Coven–Meyerowitz conjecture.** The set `{1, M, …, M^{m−1}}` forces a prime power into the tile at each of its `m − 1` steps, provided the tile has a complement with independent digits for the different primes. *Breaks* for sizes with at least three different prime factors, first at 30: there it is not known whether such a complement exists. *Would revive it:* the conjecture, or a different set of `m` integers for which any complement gives a contradiction.
2. **Carrying the lower bound for abelian groups to other groups.** The proof multiplies a tile by a prime `q`, that is, it uses that `t ↦ t^q` agrees modulo `q` with the `q`-th power in the group ring. *Breaks* without commutativity, and the conclusion is false in Thompson's group `V`, where two elements always lie in a tile with at most 3 elements.
