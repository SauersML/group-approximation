---
rg: 2
id: hyperbolic-group-without-geometric-cat0-action
kind: claim
title: "Some hyperbolic group with a finite two-dimensional classifying space acts geometrically on no proper complete CAT(0) space (OpenAI)"
---
**ESTABLISHED (literature import)** by `hyperbolic-group-without-geometric-cat0-action-via-openai`. The theorem is due to
OpenAI, [*A hyperbolic group with no geometric CAT(0) action*](https://github.com/openai/math/tree/main/preprints/A-hyperbolic-group-with-no-geometric-CAT0-action-September-25-2026), 25 September 2026.

**In plain words.** Hyperbolic groups are negatively curved when seen from far away. One could hope that each of them also acts
on a space that is nonpositively curved at every scale. This fails.

**Statement.** There are a finite connected aspherical simplicial complex `K` of dimension two and a constant `C` such that
every edge loop of length `l` in the universal cover bounds a disk diagram with at most `C l` triangles, and `pi_1(K)` has no
proper cocompact isometric action on a proper complete CAT(0) space. In particular `pi_1(K)` is hyperbolic and torsion-free,
and no finite simplicial complex homotopy equivalent to `K` has a locally CAT(0) geodesic length metric that
induces its topology.

**What it gives us.**
- Theorems on our graph that begin "let a hyperbolic group act geometrically on a CAT(0) space (or cube complex)" do not cover
  all hyperbolic groups, and no better construction of spaces will repair this. An example is
  `cubulated-hyperbolic-groups-embed-in-some-brin-thompson-group`. Statements about all hyperbolic groups, such as
  `all-hyperbolic-groups-lie-in-one-fp-simple-group`, need other means.
- This group is not virtually compact special. Otherwise a finite-index subgroup would act geometrically on a CAT(0) cube
  complex, and by the boundary criterion of Bergeron and Wise the whole hyperbolic group would do so too, perhaps on another
  complex. By `hyperbolic-one-relator-groups-are-virtually-special` it is not a one-relator group.

**Not said.** The proof chooses finite presentations at random and is not effective: it gives no presentation and no size. It
says nothing about actions that are proper but not cocompact.
