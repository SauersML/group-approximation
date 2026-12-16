---
rg: 2
id: cubulated-quotients-generated-by-a-subgroup
kind: claim
title: "A torsion-free cubulated hyperbolic group has torsion-free cubulated hyperbolic quotients onto which a given non-elementary subgroup surjects, injective with controlled centralisers on a finite set"
---

Let `G` be a torsion-free, non-elementary word hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex. Let `A ≤ G` be a non-elementary subgroup and `Q ⊂ G` a finite set. Then there is an epimorphism `φ: G -> Ḡ` such that

1. `Ḡ` is a torsion-free, non-elementary word hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex;
2. `φ(A) = Ḡ`;
3. `φ` is injective on `Q`;
4. `C_{Ḡ}(φ(a)) = φ(C_G(a))` for all `a ∈ Q − {1}`.

Without the words on cube complexes this is a theorem of Ol'shanskii (1993). The addition is that the quotient can be kept cocompactly cubulated, hence virtually special and residually finite. `A` is arbitrary; it may be contained in a hyperplane stabiliser of the given action.

**Earlier work.** The relators are Ol'shanskii's, in the form given by Minasyan (arXiv:math/0406126). The cubical small cancellation criterion is Futer–Wise (arXiv:2106.04497), after Wise, *The structure of groups with a quasiconvex hierarchy*. Close to parts 1 and 2 is Arenas, *A cubical Rips construction* (Algebr. Geom. Topol. 24 (2024), arXiv:2202.01048), Theorem 3.2 with Lemma 3.9, Corollary 3.12 and Remark 3.13: for compact special `X` and `Y` she adds relators `w_i'y_i`, `w_i' ∈ H_i`, to `π_1X * π_1Y`, for a malnormal family of free non-abelian quasiconvex subgroups `H_i` chosen in good position to the hyperplanes, and obtains a cubulated hyperbolic quotient. In the present
statement the group is only assumed to be cubulated, the quotient is shown to be torsion-free and non-elementary, and parts 3 and 4 are added; the good position is obtained by changing the cube complex (`cubulations-avoiding-cyclic-subgroups`) and not the subgroup.
