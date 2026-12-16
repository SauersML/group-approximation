---
rg: 2
id: second-filiform-cone-first-deformation-qi-invariant
kind: claim
title: For nilpotent groups whose asymptotic cone is the second graded filiform group, the first bracket of the quotient by the center that the cone forgets is a quasi-isometry invariant; so l_{6,14} and l_{6,16} are not quasi-isometric
---
**Setting.** Let `n >= 5` be odd. `Q_n` is the simply connected Lie group whose Lie algebra has a basis `a, y_1, ..., y_n` with the nonzero brackets

`[a,y_i] = y_(i+1)` for `1 <= i <= n-2`, and `[y_i,y_(n-i)] = (-1)^(i+1) y_n` for `1 <= i <= n-1`.

By a theorem of Vergne, `Q_n` and the model filiform groups `L_n` are the only Carnot groups of maximal nilpotency class. Let `G` be a simply connected nilpotent Lie group with asymptotic cone `Q_n`. Its center is a line, and the quotient `G/Z(G)` has the cone `L_(n-1)`. So the number `e(G/Z(G))` and the first deformation term `psi` of `G/Z(G)` are defined as in `filiform-cone-first-deformation-is-qi-invariant`.

**Theorem.** Let `G` and `H` be simply connected nilpotent Lie groups with asymptotic cone `Q_n`, `n >= 5` odd. If they are quasi-isometric, then `e(G/Z(G)) = e(H/Z(H))`, and if this number is finite, the first deformation terms of `G/Z(G)` and `H/Z(H)` are proportional.

**Corollary.** The groups `l_{6,14}` and `l_{6,16}` of de Graaf's list are not quasi-isometric. Here `l_{6,16} = Q_5`, and `l_{6,14}` has in addition the bracket `[y_1,y_2] = y_4`.

For this pair the known invariants give nothing: the cones agree, the real cohomology rings are isomorphic (this is checked in `qi-dim-six-via-cup-cubic-and-two-speed-rescaling`), and for the Dehn functions only bounds between `n^5` and `n^6` are known (https://arxiv.org/abs/2008.01211, Table 4).

**Lemma of independent use.** Every bilipschitz homeomorphism of `Q_n` with its Carnot-Caratheodory metric is a left translation followed by a graded automorphism. (`Q_n` is a rigid Carnot group. That global quasiconformal maps of rigid Carnot groups are affine is the subject of M. Cowling and A. Ottazzi, Global contact and quasiconformal mappings of Carnot groups, Conform. Geom. Dyn. 19 (2015). We give a direct proof for bilipschitz maps, so that no smoothness has to be discussed.)

**What it does not say.** The later terms of the deformation, and all terms with values in the center, are not reached. We searched our own graph, the web and arXiv (2026-12-16) and found no earlier proof for the pair in dimension 6.
