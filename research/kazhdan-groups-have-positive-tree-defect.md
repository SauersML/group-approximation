---
rg: 2
id: kazhdan-groups-have-positive-tree-defect
kind: claim
title: In the Cayley complex of an infinite group with property (T) a fixed positive share of the 2-cells stays broken under every rerouting, even when b_2^(2) is zero, as for SL_3(Z)
distinct_from:
  kazhdan-groups-admit-no-treeable-free-action: that is the theorem of Adams and Spatzier, which excludes a rerouting without any broken 2-cell; this excludes reroutings with arbitrarily few.
  broken-2-cells-at-least-second-l2-betti-number: that bounds the share from below by b_2^(2), which can be zero; this uses property (T) and gives a positive bound without a formula.
---

*Reroutings*, *broken* 2-cells and the *tree defect* `td(P)` are defined in `broken-2-cells-at-least-second-l2-betti-number`.

**Theorem.** Let `G` be an infinite group with property (T), `S` a finite generating set and `q : F(S) -> G` the quotient map. There are a finite subset `W` of `ker q` and `e > 0` such that
every rerouting satisfies `mu{x : a(w, x) is not 1} >= e` for some `w` in `W`. If `P = <S | R>` is a finite presentation of `G`, then `td(P) > 0`.

**Idea.** A rerouting with few broken 2-cells is almost an action of `G` on a bundle of trees. Property (T) gives an almost fixed vector near the starting point. From
this vector one can read off a centre in the tree, and the centres are almost fixed as well. So the trees can be drawn again so that the generators move the base
points much less than before. The scale at which this stops can only be the length of one edge. There it says that `G` almost preserves a partition of
its orbits into finite classes, and an infinite group with (T) cannot do that.

**What it means.**
- For `SL_3(Z)` all `b_n^(2)` are zero, and `td` is positive. So the bound `td >= b_2^(2)` is not sharp in general. The same holds for its torsion-free subgroups of finite index, which have dimension three; the question for dimension two is
  `tree-defect-equals-second-l2-betti-in-dimension-two`.
- Son's method for soficity (arXiv:2610.02213v3) needs `td = 0`. So it cannot be used for any infinite group with property (T), sofic or not.

**What is known and what is added.** No broken cells at all: Adams--Spatzier. Gaboriau and Tucker-Drob announce that the orbit relations of groups with (T) are not approximable by increasing
subrelations (arXiv:1509.00247, Proposition 3.3(1)). With Adams--Spatzier this excludes increasing sequences of forests. Approximately treeable groups have defect zero. Added here: the statement for reroutings, which need not come from
forests. We found no earlier source (searches of 2026-12-16, not exhaustive).

**Relative property (T) is not enough.** The semidirect product of `Z^2` with `SL_2(Z)` has defect zero, although it is not approximately treeable: see `amenable-kernels-keep-tree-defect-zero` and `defect-zero-does-not-imply-approximately-treeable`. An earlier version of this page asked this as an open question.

**Status.** Proved in `kazhdan-groups-have-positive-tree-defect-proof`.
