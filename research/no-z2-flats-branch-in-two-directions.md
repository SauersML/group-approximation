---
rg: 2
id: no-z2-flats-branch-in-two-directions
kind: claim
title: In a finite locally CAT(0) 2-complex with rational angles and without Z^2 in its group, every flat branches in at least two directions; in square complexes, horizontally and vertically
distinct_from:
  no-z2-with-flats-forces-branching-lines: that gives one branching line somewhere; this gives two directions for every flat, by a different argument that uses part 2 of that claim.
---

Let `X` be a finite connected 2-complex with a piecewise Euclidean metric that is locally CAT(0), such that all angles of its 2-cells are rational multiples of `pi` (for instance a square complex). Let `Gamma = pi_1(X)` act on the universal cover `X~`.

A *flat* is an isometric embedding `f: R^2 -> X~`. Let `Omega(f)` be the set of all limits of maps `g_n f(x + v_n)` with `g_n` in `Gamma` and `v_n` in `R^2`, uniform on compact sets: the flats that look locally like `f`, with directions kept.
Directions are directions of lines, without sign. A direction `u` is a *branching direction* of `f` if two flats in `Omega(f)` agree exactly on a closed half-plane whose boundary line has direction `u`. So the flats that branch are limits of `f`, not always `f` itself.

**Theorem.** If `Gamma` does not contain `Z^2`, every flat has at least two branching directions.

**Square complexes.** Let `X` be a finite nonpositively curved square complex without `Z^2` in its group. Then every flat has both the horizontal and the vertical branching direction: a flat is a grid of squares, and two flats that agree exactly on a half-plane do so along a line of the grid.

**What it rules out.** A counterexample to `flat-closing-in-dimension-two` cannot come from tilings in which all hidden information sits on lines of one direction.

**Relation to known results.** Wise (Canad. J. Math. 57 (2005), Theorem 5.12) proved that flats are limits of periodic ones in compact VH-complexes with almost malnormal edge groups. In the malnormal case two flats that cross the same sequence of edge spaces do not branch along a vertical line (Theorem 5.10).
For shifts of finite type, Zinoviadis' thesis (https://arxiv.org/abs/1603.05464, Introduction) quotes from unpublished work of Guillon, Kari and Zinoviadis that an aperiodic one with bounded radii of expansiveness has at least two nonexpansive directions, and that for tiles determined by any two adjacent sides these are the horizontal and the vertical one. The theorem above is the same phenomenon for flats, where folding is allowed too. We found no earlier statement for 2-complexes.
