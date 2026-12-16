---
rg: 2
id: fp-simple-group-not-coarsely-embeddable-in-hilbert-via-bh
kind: route
title: Embed the decidable group with isometrically embedded expanders
target: fp-simple-group-not-coarsely-embeddable-in-hilbert-space
requires:
  - countable-decidable-groups-lie-in-b-a
  - decidable-graphical-non-exact-groups-exist
---

By `decidable-graphical-non-exact-groups-exist`, item 1, there is a finitely generated group `G_exp` with solvable
word problem that contains isometrically embedded expanders. By `countable-decidable-groups-lie-in-b-a` it embeds in a
finitely presented simple group. The inclusion of a finitely generated subgroup is a coarse embedding, and expanders
do not embed coarsely in Hilbert space (Gromov). So the simple group does not either. The remark on the Baum--Connes
conjecture is explained in the claim. ∎
