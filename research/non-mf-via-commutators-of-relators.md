---
rg: 2
id: non-mf-via-commutators-of-relators
kind: route
title: "Blocked by an open question. Let a group rewrite its relators as commutators of relators, so that each model improves itself until it is a true representation"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - squaring-map-kills-marks-without-fd-representations
  - some-squaring-map-keeps-an-fd-invisible-mark
---

**This road is blocked, not refuted.** Its second requirement is open and probably false.

**The idea.** For unitary matrices `||[a,b] - 1|| <= 2 ||a - 1|| ||b - 1||`. So if a substitution of words turns every relator into a product of commutators of relators, a model with error `d` becomes a model of the same size with error at most `C d^2`. After infinitely many steps there is a true representation. If the group has an element that the substitution keeps and that no finite-dimensional representation sees, the group isn't MF.

**How far it got.** The criterion is proved: `squaring-map-kills-marks-without-fd-representations`.

**Where it stops.** By `squaring-map-forces-homological-dimension-one` every group with these properties has a finitely generated quotient of homological dimension 1 that isn't free. No such group is known, and one would violate the Atiyah conjecture for torsion-free groups.

**What the obstacle says.** An error that improves by algebra alone kills second homology, and a group without second homology is as good as free. An improvement by averages in place of words asks for the vanishing of second cohomology with coefficients in matrices. The only source for this that we know is a spectral gap.
