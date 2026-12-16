---
rg: 2
id: amenable-kernels-keep-tree-defect-zero
kind: claim
title: "Tree defect zero survives amenable kernels and amenable quotients: if N is amenable and G/N has defect zero, for example a one-relator group, then G has defect zero and is sofic"
distinct_from:
  elek-szabo-sofic-permanence: that has sofic kernel and amenable quotient; here the kernel is amenable, and the quotient has defect zero, which is more than sofic.
  broken-2-cells-at-least-second-l2-betti-number: that defines the tree defect and lists first groups with defect zero; this shows that the class is closed under extensions by amenable groups on both sides.
---

> **How to use this.** To show that `G` is sofic, find an amenable normal subgroup `N` such that `G/N` has *defect zero* (defined below). Nothing has to be known about how `G/N` acts on `N`. The kernel `N` may also be free of any rank, residually solvable, or finitely generated and residually finite (`residually-solvable-kernels-over-defect-zero`). If `G` itself has defect zero, then even all its actions are sofic (`defect-zero-makes-every-action-sofic`).
>
> *Known to have defect zero:*
> - amenable groups; free, virtually free and surface groups, and all other treeable groups;
> - limit groups, and all other approximately treeable groups (Goldbring, Seward and Tucker-Drob);
> - one-relator groups, and groups with a reducible presentation without proper powers (Son);
> - groups with a presentation in which every relator has a leading edge, with different generators (`leading-edges-save-2-cells`);
> - free-by-cyclic groups, and all coherent finitely generated virtually RFRS groups of rational dimension at most two (`coherent-rfrs-2-groups-are-approximately-treeable`);
> - all groups that are measure equivalent to such a group, for example all other lattices in the same locally compact group (`defect-zero-is-a-measure-equivalence-invariant`);
> - subgroups and increasing unions of such groups, and extensions of such groups by amenable groups, on either side (the theorem below).
>
> *Known to have positive defect, so this method does not apply:* groups with `b_2^(2) > 0`, such as the product of two free groups of rank two; every group in which a non-amenable subgroup commutes with another non-amenable subgroup; for some infinite groups with vanishing L2-Betti numbers, such as `SL_3(Z)`, a fixed share of the 2-cells always breaks too (`kazhdan-groups-have-positive-tree-defect`).

*Broken* 2-cells, *reroutings* and the *tree defect* are defined in `broken-2-cells-at-least-second-l2-betti-number`.

**Definition.** Let `G` be a countable group, `S` a countable alphabet with a map to `G` whose image generates, and `q : F(S) -> G`. We say that `G` has *defect zero* if for every finite subset `W` of `ker q` and every `e > 0` there is a rerouting `a` over some free
action of `G` with `mu{x : a(w, x) is not 1} < e` for all `w` in `W`. This does not depend on `S`. For a finite presentation `P` of `G` it says `td(P) = 0`.

**Theorem.** Let `N` be a normal subgroup of `G`.
1. If `N` is amenable and `G/N` has defect zero, then `G` has defect zero.
2. If `N` has defect zero and `G/N` is amenable, then `G` has defect zero.

Defect zero also passes to subgroups and to unions of increasing sequences of subgroups.

**Idea of 1.** Draw the orbits of `N` as trees; this is possible because `N` is amenable. A generator `s` maps one `N`-orbit to another one, but not tree to tree. So cut the orbit into large finite pieces, keep the `s`-edge at one point of each piece only, and send all other
`s`-edges of the piece along the tree to this point, over the bridge, and along the other tree. Then every square between the two orbits is saved, except at the borders of the pieces. The pieces may be different for each generator, and nothing has to be invariant.

**Consequences.**
- *Soficity.* A group with amenable kernel and sofic quotient need not be sofic, even if the quotient is residually finite: this is a theorem of Kun and Thom (arXiv:2608.06222v3, Theorems A and E; see `kun-thom-nonsofic-wreath`). It is sofic if the quotient has defect zero. So every group with amenable kernel and
  one-relator quotient is sofic.
- *A criterion.* If some group with amenable kernel and quotient `Q` is not sofic, then `Q` has positive defect. So the residually finite quotients of Kun and Thom have positive defect. They have property (T), so this agrees with `kazhdan-groups-have-positive-tree-defect`.
- *A question.* Let every group with amenable kernel and quotient `Q` be sofic. Does `Q` have defect zero? The product `Q` of two free groups of rank two has positive defect, and we do not know if all groups with amenable kernel and this quotient are sofic.
- *The semidirect product of `Z^2` with `SL_2(Z)` has defect zero.* It has an infinite subgroup with relative property (T), and it has no approximation by forests: see `defect-zero-does-not-imply-approximately-treeable`.

**Not proved: the way down.** Let `G` have defect zero and let `N` be an amenable normal subgroup. Does `G/N` have defect zero? The theorem does not say so. It is true if `N` is finite, because then `G` and `G/N` are measure equivalent (`defect-zero-is-a-measure-equivalence-invariant`), and if the extension splits, because then `G/N` is a subgroup of `G`. For other infinite `N` we do not know. A central extension of `Q` by `Z` with bounded class, with defect zero although `Q` does not have it, would show that defect zero is not an invariant of quasi-isometry: it is quasi-isometric to `Q x Z`, which contains `Q`. (Pointed out by `ga-flow`, 2026-12-16.)

**What is known and what is added.** For approximately treeable groups, statement 2 is Lemma 7.2 of Goldbring--Seward--Tucker-Drob (arXiv:2507.03195). Statement 1 fails for approximately treeable groups. For free quotients soficity was known, because such a group is built from amenable groups by amalgams over an amenable group (Elek--Szabo, Paunescu). With the theorem of Elek and Szabo on amenable quotients
this also gives all quotients with a free normal subgroup and amenable quotient, for example limit groups. So for soficity only quotients outside this class can be new; the theorem treats all one-relator quotients in the same way. We found no earlier source for statement 1 or for the soficity of all groups with amenable kernel and one-relator quotient (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `amenable-kernels-keep-tree-defect-zero-proof`.
