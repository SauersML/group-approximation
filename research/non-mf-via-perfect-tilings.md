---
rg: 2
id: non-mf-via-perfect-tilings
kind: route
title: "Dead in general. In the operator norm no vector may see a mistake in a tiling, and over a nonamenable group a mistake can't be blurred"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - nonamenable-groups-cannot-blur-tiling-mistakes
---

**This road is closed as a general principle.** The obstacle is a theorem: `amenable-by-tree-like-groups-are-mf`.

**The idea.** Let a group `L` act on an abelian torsion group `N`, and let local rules in `N`, with a central sign `J`, describe a colouring of the sites of `L`. In a near-representation the finite subgroups of `N` can be made exact, so with small errors the local rules hold for every vector, without exception. In the average norm a few mistakes would be free. Over an amenable group one can spread a mistake over many sites until nobody sees it; this is why amenable groups are MF. Over a nonamenable group there is no room for
that. So a rule with no finite solution should kill `J`.

**How far it got.** The first half is right: small errors mean no mistakes at all. It is a feature of the operator norm only.

**Where it dies.** At the step "over a nonamenable group a mistake can't be blurred". The example in `amenable-by-tree-like-groups-are-mf` has a nonamenable group `L = BS(1,2) * Z`, a rule with no solution in finite dimension, and near-representations. The rule lives on the amenable subgroup `BS(1,2)`, and it is blurred there. The same holds for every `L` that acts on a tree with amenable stabilizers.

**What is not closed.** Groups `L` without such a tree. The smallest is `F × F`, with rules that use both factors. For lamps on which `F × F` acts from the left and from the right there are near-representations as soon as the group of sites is hyperlinear (`two-sided-lamps-over-hyperlinear-groups-are-mf`). So for these lamps the road leads to the question whether a group is hyperlinear, and that is another program.
