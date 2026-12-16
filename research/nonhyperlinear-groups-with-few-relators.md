---
rg: 2
id: nonhyperlinear-groups-with-few-relators
kind: claim
title: "There is a nonhyperlinear group with 2 generators and 13 relators, and a torsion-free one with 2 generators and 26 relators"
distinct_from:
  universal-torsion-free-hosts-not-sofic-or-locally-indicable: "That shows that every group containing all finitely presented torsion-free groups is not sofic, with no count of relators; this gives counts and the stronger conclusion."
  explicit-eighteen-relator-nonsofic-group: "That is a simple group with a written presentation of moderate length, shown to be not sofic; here the first group has fewer relators and neither is hyperlinear, but they are only known through universal embeddings."
  fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three: "That bounds the cohomological dimension and does not count relators; this counts relators, and its groups have infinite cohomological dimension."
---

1. The universal group with 2 generators and 13 relators of `universal-fp-group-with-thirteen-relators` is not hyperlinear, so not sofic.
2. The torsion-free group with 8 generators and 26 relators of `universal-torsion-free-group-with-26-relators` is not hyperlinear, so not sofic. It embeds in a torsion-free group with 2 generators and 26 relators, which is then not hyperlinear either.

Two generators are the minimum, since cyclic groups are sofic. No lower bound on the number of relators is claimed. All these groups contain `Z^k` for every `k`, so their cohomological dimension is infinite. The cohomological dimension over `Z` of any nonhyperlinear group is at least 2, since groups of cohomological dimension at most 1 are free (Stallings, Swan) and free groups are residually finite. Torsion-free
examples of dimension at most 3 are on main (`fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three`). Dimension 2 is not decided here.

The conclusion rests on the two cited theorems and on the existence of a finitely presented torsion-free nonhyperlinear group, which rests on `kazhdan-commutants-are-internal`. Item 1 alone does not need that theorem: `thirteen-relator-universal-group-is-not-hyperlinear`.
