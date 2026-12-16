---
rg: 2
id: sofic-group-that-is-not-elementary-sofic
kind: claim
title: An amalgam of SL_3(Z[1/2]) and a polycyclic group over Z^2 is sofic, finitely presented, has no nontrivial amenable quotient, and is not elementary sofic
distinct_from:
  cornulier-isolated-hji-groups-are-not-elementary-sofic: that gives groups that are not elementary sofic and whose soficity is unknown; this gives a sofic one, by another obstruction.
  titz-witzel-kernel-not-elementary-sofic: the same difference.
---
**Definition** (Y. Cornulier). The class of *elementary sofic* groups is the smallest class of groups that contains the trivial group and is closed under
- subgroups,
- direct limits: a group is in the class if all its finitely generated subgroups are,
- marked limits: a finitely generated group is in the class if it is a limit of finitely generated groups in the class, in the space of marked groups,
- extensions with amenable quotient: `G` is in the class if it has a normal subgroup in the class with amenable quotient.

Every elementary sofic group is sofic.

**Theorem 1.** Let `H` be a finitely presented group without nontrivial amenable quotients. Then no elementary sofic group has a subgroup isomorphic to a nontrivial quotient of `H`. In particular, if `H ≠ 1`, then `H` is not elementary sofic.

**Theorem 2.** Let `K = SL_3(Z[1/2])`, let `Heis = ⟨x, y, c | c = [x,y] central⟩`, let `V = Heis ⋊ ⟨t⟩` with `txt^{-1} = x^2 y`, `tyt^{-1} = xy`, and let `G` be the amalgam of `K` and `V` in which `c` is identified with `e_12(1)` and `t` with `e_13(1)`. Then `G` is finitely presented and sofic, it contains `K`, and it has no nontrivial amenable
quotient. So `G` is a sofic group that is not elementary sofic.

**The question it answers.** Y. Cornulier, *A sofic group away from amenable groups*, arXiv:0906.3374v2 (Math. Ann. 350 (2011), 269–275), p. 2, Question 5: "Is there any sofic group that is not elementary sofic?" Yes. Cornulier adds (p. 3) that "it is very reasonable to conjecture a positive answer".

**Consequence.** The class of elementary sofic groups is not closed under amalgams over `Z^2`, because `K` is residually finite and `V` is solvable. Cornulier proved that it is closed under free products.

**What it does not say.** Soficity of `G` is not new: it is the theorem of Elek and Szabó, and independently of Păunescu, on amalgams over amenable subgroups. For non-amenable finitely presented simple groups, such as Thompson's group `T` and the Burger-Mozes groups, Theorem 1 only recovers Cornulier's result that they are not elementary sofic; whether they are sofic stays open.
