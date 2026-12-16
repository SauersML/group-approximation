---
rg: 2
id: simple-titz-witzel-full-cstar-algebras-fail-llp
kind: claim
title: The full C*-algebras of the five simple Titz Mite-Witzel groups fail the local lifting property
distinct_from:
  titz-witzel-lattices-fail-lp: that is failure of the lifting property, by another argument; this is failure of the local lifting property, which implies it but rests on unrefereed preprints.
  f2xf2-full-cstar-algebra-fails-llp: that is the general statement for groups that contain F2 x F2; this is the instance for these five groups.
---

**Statement.** Let `G` be one of the five simple groups of Titz Mite and Witzel (`titz-witzel-simple-kazhdan-cat0-lattices-exist`). Then the full group C*-algebra `C*(G)` does not have Kirchberg's local lifting property.

**Trust.** The proof needs `f2xf2-full-cstar-algebra-fails-llp`, which rests on two preprints that are not refereed: Ioana, https://arxiv.org/abs/2611.36797, and Roydor, https://arxiv.org/abs/2611.31147.
We read neither proof. By their abstracts, each of them alone gives what is needed. The five groups themselves come from two further preprints: Titz Mite and Witzel, https://arxiv.org/abs/2509.05054v2, and, for the word "simple", Lecureux and Witzel, https://arxiv.org/abs/2605.06163.

**What follows, if these preprints are right.** These groups are Kazhdan and not residually finite, but they are not candidates for a non-hyperlinear group by way of `llp-non-rf-kazhdan-group-is-non-hyperlinear`, which needs the local lifting property. Whether they are hyperlinear stays open.
