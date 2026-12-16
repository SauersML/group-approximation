---
rg: 2
id: no-conjugate-points-without-nonpositive-curvature
kind: claim
title: "Some closed 3-manifold has a metric without conjugate points but no metric of nonpositive curvature, and its group acts geometrically on no proper CAT(0) space (OpenAI)"
---
**ESTABLISHED (literature import)** by `no-conjugate-points-without-npc-via-openai`. The theorem is due to
OpenAI, [*A Three-Manifold Without Conjugate Points and Without a Nonpositively Curved Metric*](https://github.com/openai/math/tree/main/preprints/A-Three-Manifold-Without-Conjugate-Points-and-Without-a-Nonpositively-Curved-Metric-September-24-2026), 24 September 2026.

**In plain words.** If a space is curved like a saddle everywhere, then two geodesics that start at one point never focus again.
For closed manifolds one asked whether the converse holds after changing the metric. It does not, already in dimension three.

**Statement.** Let `S` be a torus with one open disk removed. Glue two copies of `S x S^1` along their boundary tori by
`h_2 = h_1 + f_1`, `f_2 = h_1`, where `h_i` is the boundary curve and `f_i` the circle factor of the `i`-th piece. The resulting
closed connected orientable 3-manifold `M` has a smooth Riemannian metric without conjugate points and none of nonpositive
sectional curvature. Moreover `pi_1(M)` has no proper cocompact isometric action on a nonempty proper CAT(0) space.

**What it gives us.** An explicit small group (two copies of `F_2 x Z`, glued along `Z^2`) that is the group of a closed
manifold without conjugate points and yet not a CAT(0) group. So "no conjugate points" is not a way to find CAT(0) actions. The
obstruction for this gluing goes back to Leeb, and to Kapovich and Leeb for actions; new is the metric. Compare
`hyperbolic-group-without-geometric-cat0-action`, where the group is hyperbolic but not explicit. The same manifold also has no metric
without focal points (with a theorem of Ivanov and Kapovitch).
