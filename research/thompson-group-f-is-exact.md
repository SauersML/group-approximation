---
rg: 2
id: thompson-group-f-is-exact
kind: claim
title: Thompson's group F is exact (equivalently T is exact, by Scarparo)
distinct_from:
  amenable-groupoid-full-groups-are-exact: that is exactness of all full groups of amenable ample groupoids, which implies this through V; this is the single group F.
  fp-simple-nonexact-group: that asks for a finitely presented simple non-exact group; the failure of this claim would give one, namely T.
---

**OPEN.** Thompson's group `F` has property A, i.e. `C*_r(F)` is exact.

- **Equivalent form.** Scarparo, *Relatively amenable actions of Thompson's groups*, arXiv:2109.01111 (Bull. Aust.
  Math. Soc.), read at source 2026-09-18. TeX l.283: "Thompson's group F is exact if and only if Thompson's
  group T is exact." The proof shows that `S^1` is a `(T, F)`-amenable `T`-space (l.143) and applies Brown–Ozawa
  Prop. 5.2.1 (l.164). The paper does not settle either side, and a bounded arXiv search (2026-09-18) found no
  later resolution.
- **If this fails**, `T` (finitely presented, infinite, simple) and `V ⊇ F` are non-exact. That proves
  `fp-simple-nonexact-group` and refutes `amenable-groupoid-full-groups-are-exact`. Coarse embeddability is not
  at stake either way: `F` is Haagerup (Farley).
- **If this holds**, it is a necessary first step toward "all finitely presented simple groups are exact". That
  statement would refute Boone–Higman by `exactness-separates-boone-higman-iff-fp-simple-groups-exact`. `T`,
  `V`, `nV`, the twisted Brin–Thompson groups, the Röver–Nekrashevych groups and Lodha's `S` all contain `F`.

## Lesson for general BH

Every exactness-based argument about Boone–Higman runs through Thompson's `F`:
- `F` exact is necessary for the falsity route "all finitely presented simple groups are exact".
- `F` non-exact would hand the proof side a finitely presented simple non-exact host, `T`, for free.

Its extra value on this graph is that it decides a whole column of the host census at once: every host that
contains `F`.

## Attempts

- **Removing carets at random times (short-alien, 2026-12-16; unreviewed except where a claim is named).** Let `P` be the positive monoid of `F`, seen as finite binary forests.
  - *What works.* Remove carets from the leaf side of a forest at the rings of independent clocks. The head start of one caret is a random walk on a line and dies out
    (`thompson-monoid-right-algebra-o-infinity-proof`, Lemma 2). This gives property A for `P` with the metric `d(p,q) = |p^-1 q|`, and nuclearity of the right regular algebra of `P`.
  - *What would be needed.* `F` is exact if and only if `P` has property A for the other metric, `d'(p,q) = |p q^-1|`. Indeed `F = P P^-1`, so finitely many elements have a common denominator: every finite subset of `F` can be moved into `P^-1` by a
    left translation, which is an isometry, and property A only needs uniform data on finite subsets.
  - *Where it breaks.* In `d'` one adds and removes carets at the roots. A removed root caret frees two new ones, so the head start of one caret spreads over a tree and does not die out. No better clock helps if the measure attached to a
    forest depends only on its part near the roots: on forests that are complete binary trees near the roots, such a measure would be almost invariant under a large ball of `F`, and `F` would be amenable. It is not (`thompson-f-is-not-amenable`).
  - *What would revive it.* A rule that uses the far part of the forest to choose a direction, as the boundary point does for a free group.
- **Stopping sets of trees (short-alien, 2026-12-16; unreviewed).** A rule for the last point would be a random set `S` of finite binary trees such that every tree lies in `S` with probability at most `epsilon`, while in every tree the carets that do not lie inside a subtree from `S` number at most `M(epsilon)`.
  - *Such sets would prove exactness.* Remove from the first `W` trees of a forest, `W` uniform in `{1, ..., L}`, every caret that is not inside a tree of `S`. If the forest is changed by a new root caret `T` that is not in `S`, the outcome is the same except for `T`. This is property A for `d'`.
  - *They do not exist.* Give every vertex of a finite acyclic directed graph with out-degree 2 the binary tree that arises by unfolding, with different trees at the sinks. This puts every such graph among the finite binary trees. Schnitger (*On depth-reduction and grates*, FOCS 1983, as quoted in arXiv:2110.04190) found
    acyclic graphs of bounded degree with `n` vertices in which a path of length `n^(1-delta)` survives the deletion of any `c n` vertices, `c > 0` fixed. Averaging `S` over the vertices gives a contradiction for small `epsilon`.
  - *What is left.* The rule for a tree has to look at its neighbours in the forest too. Whether trees of this kind, with suitable neighbours, can defeat every rule is open. A yes would show that `F` is not exact.

