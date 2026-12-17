---
rg: 2
id: mixing-actions-of-subgroups-of-q-mix-of-all-orders-proof
kind: route
title: "A torsion-free abelian group without Z^2 has rank one"
target: mixing-actions-of-subgroups-of-q-mix-of-all-orders
requires:
  - which-abelian-groups-have-mixing-of-all-orders
---

A torsion-free group contains no nontrivial finite groups and no Prüfer groups. So by `which-abelian-groups-have-mixing-of-all-orders` condition 1 holds exactly if `G` contains no `Z²`. This means that the torsion-free rank of `G` is at most 1. A torsion-free abelian group embeds in `G ⊗ Q`, and this is isomorphic to `Q` if the rank is 1. QED

*Remark.* The proof of the general theorem uses a theorem of Amoroso and Zannier on heights in infinite abelian extensions of number fields. For torsion-free `G` only finite extensions occur there, and Northcott's theorem is enough.
