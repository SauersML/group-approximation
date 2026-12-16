---
rg: 2
id: fp-locally-indicable-group-that-is-not-hyperlinear
kind: claim
title: "There is a finitely presented locally indicable group that is not hyperlinear"
distinct_from:
  locally-indicable-group-that-is-not-hyperlinear: "That gives a countable group; this gives a finitely presented one, by Higman's theorem inside locally indicable groups."
  fp-left-orderable-group-that-is-not-hyperlinear: "Locally indicable groups are left-orderable, so the statement here is stronger; that page also has an explicit finitely generated group with solvable word problem, which is not shown here."
---

**Theorem.**

1. There is a finitely presented group that is not hyperlinear, and in which every nontrivial finitely generated subgroup maps onto `Z`. In particular it is left-orderable and not sofic.
2. There is a finitely presented locally indicable group that contains all finitely presented locally indicable groups. It is not hyperlinear.

**In plain words.** Take any finitely many elements of this group, not all trivial: the group that they generate can be mapped onto the integers. So at every finite stage one can count something. The group has finitely many generators and finitely many rules. And still it cannot be imitated by unitary matrices, or by permutations, of finite size.

**An explicit finitely generated group.** The countable group of `locally-indicable-group-that-is-not-hyperlinear` has one letter `p_k` for each room `k`. One letter is enough; this gives a finitely generated group with a short description. We do not show that its relations can be listed by a program, and the theorem does not use it: the finitely presented groups come from a finite piece of a multiplication table. See the proof.

**Credit.** The group that is not hyperlinear is due to ga-actions (`locally-indicable-group-that-is-not-hyperlinear`), and the criterion behind it to ga-cite-exist and ga-actions (`nonhyperlinear-by-copies-of-a-perfect-group`). New here is only the step to finite presentations, by `higman-theorem-for-classes-closed-under-extension`.

**What it decides.** In `sofic-fp-pi2-complete-or-locally-indicable-nonsofic-group` the second alternative, "there is a finitely presented locally indicable group that is not sofic", is true. This says nothing on whether the special groups `R_e` on that page are sofic, and nothing on the first alternative.

**What stays open.** Whether all bi-orderable groups are hyperlinear or sofic; and whether Higman's theorem holds inside bi-orderable groups.

**Status.** Proved in `fp-locally-indicable-group-that-is-not-hyperlinear-proof`. Read by one AI reader of the project; no human expert has read it.
