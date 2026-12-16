---
rg: 2
id: groups-with-hyperbolic-quotients-have-cheap-tiles
kind: claim
title: If a group has an acylindrically hyperbolic quotient, any m elements lie in a tile with at most 2m^2 elements, whatever the kernel is
distinct_from:
  general-type-hyperbolic-actions-are-monotileable: that needs a monotileable kernel and gives m + 2 elements when the kernel is trivial; this has no condition on the kernel, and the price is quadratic.
  tile-cost-between-linear-and-exponential: that gives a cubic bound for one group; this gives a quadratic bound for a large class, and shows that it is sharp up to a constant when the kernel is infinite and abelian.
artifacts:
  - research/artifacts/tree-lattices/colours-point-outward.svg
---

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates of `T`. Let `f_G(m)` be the smallest `N` such that any `m` elements of `G` lie in a tile with at most `N` elements.

## Statement

Let `K` be a normal subgroup of `G` such that `G/K` is acylindrically hyperbolic, for instance a free group of rank at least 2. Nothing is assumed about `K`.

1. **Every such group is monotileable**, and `f_G(m) ≤ 2m^2 − m + 1` for all `m ≥ 2`.
2. If `G/K` has no nontrivial finite normal subgroup and `K` is finite, then `f_G(m) ≤ m + 2|K|`.
3. Suppose that `G` has an amenable normal subgroup that contains an infinite abelian group. Then there is a constant `κ > 0` with `f_G(m) ≥ κ m^2` for all `m`.

So for finite kernels the cost is linear, and for infinite abelian kernels it is quadratic, up to a constant factor from both sides.

**Examples.**

- For every group `K` whatsoever, `K × F_2` is monotileable, with at most quadratic cost. Here `F_2` is the free group of rank 2.
- The integers are expensive, but `Z × F_2` is cheap: `κ m^2 ≤ f(m) ≤ 2m^2`. In `Z` alone the cost is `2^{m−1}`, given the Coven–Meyerowitz conjecture (`integers-need-exponentially-large-tiles`).
- For the lamplighter group over a free group, `Z/2 ≀ F_2`, the cost is quadratic. This improves both bounds in `tile-cost-between-linear-and-exponential`.
- Statement 3 needs no hyperbolic quotient: every infinite abelian group and every lamplighter group `Z/2 ≀ H` over an infinite group `H` has at least quadratic cost.

![Colours that point outward](artifacts/tree-lattices/colours-point-outward.svg)

**Idea of 1.** In a free quotient there is always a way out. Place translates of the given set from the inside to the outside. Inside one coset of the kernel they would overlap, since nothing is known about the kernel. So give the tile extra elements, one for each of about `2m^2` colours. Each colour sends its translates into another coset, further out. Colour the uncovered elements so that two elements of the same colour never collide. Each element collides with at most `m^2` others in each colour, and by a theorem of Haxell twice as many colours are enough, and one spare colour, since for each coset one direction may point back.

**Idea of 3.** Two sets of `n` numbers, `{0, …, n−1}` and `{n, 2n, …, n^2}`, have all differences up to `n^2`. So the centres of a tiling around these `2n` numbers are at least `n^2` apart.

**Several factors.** If `G/K` is a product of `n` such groups, then `f_G(m) ≤ 2m^2 − m + n`. If `K` is trivial and no factor has a nontrivial finite normal subgroup, then `f_G(m) = m + n` for all large `m`: `tile-cost-counts-the-factors`.

**What was known.** Acylindrically hyperbolic groups are monotileable (MacManus and Mineh, [arXiv 2401.09545](https://arxiv.org/abs/2401.09545)), and extensions of monotileable groups by monotileable groups are monotileable (Chou). Whether every group is monotileable is open, see `every-group-is-monotileable`. We found no earlier statement for a quotient with an arbitrary kernel, and none about quadratic cost (this graph, one web search, and the two closest papers, 2026-12-16: MacManus and Mineh; Cecchi Bernales, Molina and Rivas, [arXiv 2611.34879](https://arxiv.org/abs/2611.34879)).
