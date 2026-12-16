---
rg: 2
id: detours-to-a-tree-have-logarithmic-length
kind: claim
title: "How long must detours be to make a group look like a tree? Bounded on average only for virtually free groups; of order log(1/e) for Z^d and for surface groups if a share e of the 2-cells may break; heavy tails for every group that is not hyperbolic"
distinct_from:
  broken-2-cells-at-least-second-l2-betti-number: that counts how many 2-cells must break; this measures how long the detours must be when few break.
  amenable-kernels-keep-tree-defect-zero: that shows that almost nothing must break for many groups, without a bound for the detours.
---

*Broken* 2-cells and *reroutings* `a` are defined in `broken-2-cells-at-least-second-l2-betti-number`. The word `a(s, x)` is the detour that replaces the edge from `x` to `sx`, and `|a(s, x)|` is its length.

**Definition.** Let `P = <S | R>` be a finite presentation of `G` with `td(P) = 0`. For `e > 0` let `L_P(e)` be the infimum of the mean total length of the detours,

    sum over s in S of the integral of |a(s, x)| dmu(x),

over all reroutings for which the measures of the broken 2-cells have sum at most `e`. We call `L_P` the *detour length*. For another finite presentation `P'` of `G` there is a constant `C` with `L_(P')(C e) <= C L_P(e)`. So the growth of `L_P` for `e -> 0` is an invariant of `G`, up to constants.

**Theorem.**
1. *Bounded.* `L_P` is bounded if and only if `G` is virtually free.
2. *Not hyperbolic.* Let `G` not be hyperbolic, and let `D` be the Dehn function of `P`. There are `c, C > 0` such that for every rerouting with broken share at most `e` and every number `l >= 1` with `D(C l) <= 1/(2e)`

        mu{x : |a(s, x)| > l for some s in S}  >=  c / l.

   So if `D` is bounded by a polynomial, `L_P(e) >= c' log(1/e)` for small `e`.
3. *Exact order.* For `Z^d` with `d >= 2` and for the fundamental groups of closed orientable surfaces of genus at least 1 there are `c, C > 0` with

        c log(1/e)  <=  L_P(e)  <=  C log(1/e)   for all small e.

**Pictures.**
- *Not hyperbolic.* Take a fat triangle. If no edge on its boundary has a long detour and no 2-cell inside is broken, the boundary is drawn into a tree. In a tree triangles are tripods, so the triangle would be thin. So every fat triangle of size about `l` has an edge with a detour longer than `l` on its boundary, and such edges cannot be rarer than `1/l`. The scales
  1, 2, 4, 8, ... contribute the same amount each.
- *Hyperbolic surfaces.* Every saved 2-cell sends one unit of area through the edges to some broken 2-cell. If broken cells are rare, the way is of length `log(1/e)`. A detour can carry only as much area as it is long.

**What it means.**
- Among groups with defect zero, this separates virtually free groups from all others by a number, and the first possible growth that we see is the logarithm.
- In computer science one asks for spanning trees of finite graphs with small average stretch; for the square grid with `n` points the answer is of order `log n` (for the background see Alon, Karp, Peleg, West, *A graph-theoretic game and its application to the k-server problem*). `L_P` is the same question for an infinite group, where the share of broken cells takes the place of the size.

**Open.** Is `L_P(e) >= c log(1/e)` for every finitely presented group with defect zero that is not virtually free? By 1 to 3 the open cases are hyperbolic groups that are not surface groups, and groups with a fast Dehn function. How does `L_P` grow for the semidirect product of `Z^2` with `SL_2(Z)`? For the product of a free group with `Z` it is of order `1/e`: see `commuting-directions-force-long-detours`.

**What is known and what is added.** Statement 1 is Bowen's theorem on integrable embeddings into free groups (*Integrable orbit equivalence rigidity for free groups*, arXiv:1601.00023v1, Theorem 1.1) with a compactness argument. Statement 2 has a relative: a cobounded measure equivalence coupling from a hyperbolic to a non-hyperbolic group that is bounded in one direction can be `L^p` in the other one only for `p` below a bound (Delabie, Koivisto, Le Maitre, Tessera, arXiv:2411.10250v2). There the target is any hyperbolic group
and nothing is broken; the rate `1/l` and the broken share do not appear in what we read. The upper bound for `Z^d` uses the theorem of Fakcharoenphol, Rao and Talwar on random trees. We found no earlier source for the
definition, for 2, or for surface groups (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `detours-to-a-tree-have-logarithmic-length-proof`.
