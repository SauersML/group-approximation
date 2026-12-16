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

> **Question: do tiles see C*-simplicity?** Let `G` be an infinite countable group. If `G` is C*-simple, is `f_G(m) ≤ Cm` for some constant `C` that depends on `G`? If `G` is not C*-simple and has no nontrivial finite normal subgroup, is `f_G(m) ≥ κ m^2` for some `κ > 0`?
>
> A group is C*-simple if its reduced C*-algebra has no nontrivial closed two-sided ideal. By a theorem of Kennedy this means: for every amenable subgroup `A` and every finite set `P` of nontrivial elements, some conjugate of `A` does not meet `P` (`cstar-simple-iff-amenable-subgroups-not-confined`).
>
> **Linear cost is proved** for linear groups over all fields whose largest amenable normal subgroup is finite (`tile-cost-gap-for-linear-groups`); products and direct sums of nonabelian free groups and of acylindrically hyperbolic groups without nontrivial finite normal subgroups (`tile-cost-counts-the-factors`); `F_2 ≀ L` for every group `L` (`wreath-products-with-free-groups-have-cheap-tiles`); all groups of homeomorphisms of the Cantor set that contain Thompson's group `V` (`groups-containing-v-have-linear-tile-cost`). A proof for all C*-simple groups would show that they are monotileable.
>
> **At least `κ m^2` is proved** for all countable torsion-free groups that are not C*-simple (`amenable-confined-subgroups-make-tiles-expensive`), and for all groups with an infinite amenable normal subgroup `A`, with one possible exception: `A` has bounded exponent, has only finite abelian subgroups, and is not locally finite. We know no such group (`wreath-products-with-free-groups-have-cheap-tiles`).
>
> **Thompson's group `T`** is C*-simple (`thompson-f-not-amenable-iff-thompson-t-cstar-simple`), because Thompson's group `F` is not amenable (`thompson-f-is-not-amenable`, a theorem of OpenAI, [*Thompson's group F is nonamenable*](https://github.com/openai/math/tree/main/preprints/Thompsons-group-F-is-nonamenable-September-23-2026), 23 September 2026). So the question predicts linear cost for `T`. We do not know whether this is true. Our bound `m^2/16` for `T` was proved only for the case that `F` is amenable, so it says nothing any more.

*An earlier version of this page* asked whether the cost is linear whenever the largest amenable normal subgroup is finite. The answer is no. In the group of all automorphisms of the planar tree with three edges at every vertex that reverse the cyclic order at only finitely many vertices, this subgroup is trivial, but the cost is at least `m^2/64` (`amenable-confined-subgroups-make-tiles-expensive`).

**A surprise.** The simplest infinite group is among the most expensive ones. In a free group of rank at least 2, one extra element is always enough. In the integers each new element can double the size of the tile (proved up to five elements, and for any number given a conjecture on tiles of the integers).

**Tiles do not see soficity.** If `L` is a countable group that is not sofic (such groups exist, `openai-leavitt-unit-nonsofic`), then `L * Z` is not sofic either, but any `m` elements of it lie in a tile with at most `m + 1` elements, by a theorem of MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545)).

**The question.** Is `f_G(m)` finite for every finitely generated group `G` and every `m`? How fast does it grow?

A positive answer would show that every group is monotileable, an open question of Chou (1980) and Weiss (2001), see `every-group-is-monotileable`. A negative answer need not contradict it: a group may have tiles around all finite sets, but no bound.

![Four hours that force the whole clock](artifacts/tree-lattices/clock-of-eight.svg)

## What is known here

| Groups | Size of a tile around `m` elements | Page |
|---|---|---|
| groups of general type on a hyperbolic space in which every nontrivial element moves generic limit points, for instance free groups of rank at least 2 | `m + 1` for `m ≥ 6`, never more | `tile-cost-counts-the-factors`; for acylindrically hyperbolic groups the upper bound is due to MacManus and Mineh |
| acylindrically hyperbolic groups with largest finite normal subgroup `K`, for instance all hyperbolic groups that are not virtually cyclic | at most `m + |K|` | `completing-finite-sets-counts-direct-factors` |
| products of `n` such groups with trivial `K`, for instance `F_2 × F_2` with `n = 2` | exactly `m + n` for `m ≥ 4n^2 + n + 1` | `tile-cost-counts-the-factors` |
| fibre products of two free groups of rank at least 2 over an infinite group, for instance all pairs in `F_2 × F_2` with the same exponent sum | at most `m + 2`, and 2 is best possible, although no subgroup of finite index is a product of two infinite groups | `fibre-products-need-two-added-elements` |
| direct sum of infinitely many free groups of rank 2 | at most `2m − 1`, at least `m + m^{2/3}/4` for large `m` | `tile-cost-counts-the-factors` |
| wreath products `F_2 ≀ L`, for every group `L` whatsoever | at most `2m`; exactly `m + |L|` for large `m` if `L` is finite | `wreath-products-with-free-groups-have-cheap-tiles` |
| Thompson's group `V`, and every group of homeomorphisms of the Cantor set that contains it | at most `3m − 2`; exactly 3 for `m = 2` | `groups-containing-v-have-linear-tile-cost`, `op-small-tiles-in-groups-containing-v` |
| Brin's groups `nV`, `n ≥ 2`, and the group of all homeomorphisms of the Cantor set | at most `m + 1` | `one-added-element-is-enough-in-brins-group-2v` |
| the automorphisms of the planar tree with three edges at every vertex that reverse the cyclic order at only finitely many vertices | at least `m^2/64`, although the largest amenable normal subgroup is trivial | `amenable-confined-subgroups-make-tiles-expensive` |
| Thompson's group `T` | not known. Our bound `m^2/16` needed Thompson's group `F` to be amenable, and it is not (`thompson-f-is-not-amenable`) | `amenable-confined-subgroups-make-tiles-expensive` |
| infinite amenable groups with elements of unbounded order or an infinite abelian subgroup (we know no others) | at least `κ m^2` | `wreath-products-with-free-groups-have-cheap-tiles` |
| all linear groups, over any field | at most `m + C` if the largest amenable normal subgroup is finite, for instance `m + 2` for `SL_3(Z)` (`linear-groups-have-finite-completion-number`); at least `κ m^2` if it is infinite; nothing in between | `tile-cost-gap-for-linear-groups` |
| right-angled Artin groups | `m + n` for large `m` if the centre is trivial, where `n` is the number of irreducible factors; at least `κ m^2` otherwise | `tile-cost-counts-the-factors` |
| groups with an acylindrically hyperbolic quotient, for instance `K × F_2` for any group `K` whatsoever | at most `2m^2`; at least `κ m^2` if the kernel is infinite and abelian | `groups-with-hyperbolic-quotients-have-cheap-tiles` |
| groups acting faithfully on a rooted tree with at most `q` children per vertex; all finitely generated linear groups | at most `q^{m−1}` | `tiles-of-bounded-size-in-rooted-tree-groups` |
| the integers | at most `2^{m−1}`; sharp for `m ≤ 5`, and for all `m` given the Coven–Meyerowitz conjecture, which a preprint of September 2026 claims to prove | `integers-need-exponentially-large-tiles` |
| Prüfer group `Z(p^∞)` | exactly `p^{m−1}` | `tile-sizes-in-abelian-groups` |
| Grigorchuk's group | at most `2^{m−1}`, at least `κ m^2` | `tiles-of-bounded-size-in-rooted-tree-groups`, `wreath-products-with-free-groups-have-cheap-tiles` |
| the lamplighter group over a free group, `Z/2 ≀ F_2` (finitely generated) | quadratic: between `κ m^2` and `2m^2` | `groups-with-hyperbolic-quotients-have-cheap-tiles` |
| the lamplighter group `Z/2 ≀ Z` | at most `2^{m−1}`, at least `κ m^2`; for large balls more than `m^{1.15}` | `tiles-of-bounded-size-in-rooted-tree-groups`, `groups-with-hyperbolic-quotients-have-cheap-tiles`, `lamplighter-tiles-are-much-larger-than-balls` |
| vector spaces over the field with `p` elements | quadratic: at least `κ m^2`, at most `1 + (p−1)m(m−1)/2` | `tile-cost-gap-for-torsion-abelian-groups` |
| infinite torsion abelian groups | polynomial (at least quadratic), exponential or infinite, and nothing in between; which one is read off from the orders of the elements | `tile-cost-gap-for-torsion-abelian-groups` |
| direct sum of `Z/q` over all primes `q` (not finitely generated) | no bound, already for `m = 2` | `tile-sizes-in-abelian-groups` |

So very different kinds of behaviour occur: linear, quadratic, exponential (in the integers given the conjecture), and no bound at all. Free directions make tiles cheap: the integers cost `2^{m−1}`, given the conjecture, but `Z × F_2` costs at most `2m^2`. Among the linear ones the number of extra elements can be read off exactly in many cases: it is the number of factors.

## Questions

1. Is there a finitely generated group with `f_G(2) = ∞`? In abelian groups this happens exactly if elements of infinitely many prime orders exist, but those groups are not finitely generated.
2. We know linear, quadratic and exponential cost. Does any other growth occur, for instance `m^{3/2}` or `m^3`? In linear groups there is a gap between linear and quadratic cost (`tile-cost-gap-for-linear-groups`). The same gap holds for hyperbolic groups: those that are not virtually cyclic cost at most `m + C`, and the infinite virtually cyclic ones at least `κ m^2`. Is there a gap for all groups? Is there a group whose cost lies between all polynomials and all exponential functions? No torsion abelian group is of this kind (`tile-cost-gap-for-torsion-abelian-groups`).
3. The question in the box above. For linear groups the completion number `k(G)`, the smallest `C` with `f_G(m) ≤ m + C`, is finite exactly if the largest amenable normal subgroup is finite. In general `k(G)` can be infinite for C*-simple groups, for instance for `F_2 ≀ Z` (`tile-cost-counts-the-factors`); for exact values see `completing-finite-sets-counts-direct-factors`.
4. Balls instead of arbitrary sets: in which groups is the smallest tile around the ball of radius `n` at most a constant times larger than the ball? True in free groups. False in the lamplighter group `Z/2 ≀ Z`, where every such tile is exponentially larger (`lamplighter-tiles-are-much-larger-than-balls`). What about the other groups of exponential growth?

## Attempts

1. **Sharpness in the integers without the Coven–Meyerowitz conjecture.** The set `{1, M, …, M^{m−1}}` forces a prime power into the tile at each of its `m − 1` steps, provided the tile has a complement with independent digits for the different primes. *Breaks* for sizes with at least three different prime factors, first at 30: there it is not known whether such a complement exists. *Would revive it:* the conjecture, or a different set of `m` integers for which any complement gives a contradiction.
2. **Carrying the lower bound for abelian groups to other groups.** The proof multiplies a tile by a prime `q`, that is, it uses that `t ↦ t^q` agrees modulo `q` with the `q`-th power in the group ring. *Breaks* without commutativity, and the conclusion is false in Thompson's group `V`, where two elements always lie in a tile with at most 3 elements.
