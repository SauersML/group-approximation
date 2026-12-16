---
rg: 2
id: commuting-directions-force-long-detours
kind: claim
title: "For the product of a free group with Z, detours to a tree have mean length of order 1/e if a share e of the 2-cells may break; the same lower bound holds whenever a nonamenable subgroup commutes with an undistorted element of infinite order"
distinct_from:
  detours-to-a-tree-have-logarithmic-length: that finds the order log(1/e) for Z^d and for surface groups; this finds a power of 1/e for other groups with defect zero.
  amenable-kernels-keep-tree-defect-zero: that shows that almost nothing must break for these products; this says what it costs.
---

*Broken* 2-cells and *reroutings* `a` are defined in `broken-2-cells-at-least-second-l2-betti-number`, the *detour length* `L_P` in `detours-to-a-tree-have-logarithmic-length`.

**Theorem.** Let `P` be a finite presentation of `G`. Let `H` be a finitely generated nonamenable subgroup of `G`, and `z` an element of infinite order that commutes with `H` and is undistorted: `|z^m| >= k m` for some `k > 0` and all `m >= 1`. There is `c > 0` such that for every rerouting with broken share at most `e` and every number `l` with `1 <= l <= c/e`

    mu{x : |a(s, x)| > l for some s in S}  >=  c.

So the mean total length of the detours is at least `c^2/e` for small `e`.

**Corollary.** Let `n >= 2`. For the product of the free group of rank `n` with `Z` there are `c, C > 0` with `c/e <= L_P(e) <= C/e` for all small `e`.

**Picture.** Take `x` and the far point `z^m x`, and join them in the tree. If the detours of the generators of `H` are short compared with `m`, then `x` and its neighbour `hx` have almost the same path, up to the two ends. So the middle part of the path is almost invariant under `H`. But it is a finite set, and a nonamenable group has no almost invariant finite sets. So for a fixed share of all
points some generator has a detour at least as long as a fixed part of `m`, if no 2-cell between the two paths is broken, and that is likely for `m` up to `c/e`.

**What it means.** The detour length sorts the groups with defect zero:

| Group | Detour length |
|---|---|
| virtually free, and only these | bounded |
| `Z^d` with `d >= 2`, surface groups of genus at least 1 | `log(1/e)` |
| free group of rank at least 2, times `Z` | `1/e` |

- If `L_P(e)` grows more slowly than `1/e`, then every undistorted element of infinite order has an amenable centralizer, because a nonamenable group has a finitely generated nonamenable subgroup.
- For `Z^2` there are reroutings, with nested boxes, in which detours longer than `l` have probability at most `C/l`. Here, in every rerouting, a fixed share of all points has a detour longer than `l`, for every `l` up to `c/e`. So the detours do not only have a large mean, they run away.

**Open.** Which functions occur as detour lengths? Is there a group with defect zero whose detour length grows faster than every power of `1/e`? What is it for the semidirect product of `Z^2` with `SL_2(Z)`?

**What is known and what is added.** That the product of a free group of rank at least 2 with `Z` is not treeable is known (Pemantle and Peres, *Nonamenable products are not treeable*; Gaboriau). The proof here is a version with numbers of the idea of Pemantle and Peres, who compare the tree paths at two levels of the product. Added: the rate, and that some 2-cells may break. We found no earlier source (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `commuting-directions-force-long-detours-proof`.
