---
rg: 2
id: product-full-groups-contain-two-tapes-proof
kind: route
title: "A properly infinite clopen set contains a clopen set that is two copies of itself, and prefix replacement on two of these gives 2V"
target: product-full-groups-contain-two-tapes
requires: [nekrashevych-symmetric-and-alternating-full-groups, brin-groups-nv-are-fp-and-simple, total-collapse-holds-for-every-matrix-ideal]
---

**1. A set that is two copies of itself.** Let `W`, `f_0`, `f_1` be as in the definition of properly infinite, and put `Y = W - f_0 W`. This is a clopen set, and it is not empty because it contains `f_1 W`. *Claim:* there are compact open bisections `g_0, g_1` with source `Y` whose ranges are disjoint with union `Y`.

*Proof.* For finite disjoint unions of clopen sets of units write `P ~ Q` if `P` and `Q` can be cut into finitely many clopen pieces that are matched by compact open bisections. This is an equivalence relation and compatible with disjoint unions, written `+`. We have
- `W = f_0 W + Y ~ W + Y`,
- `Y = f_1 W + (Y - f_1 W) ~ W + Z` with `Z = Y - f_1 W`.

So `Y + Y ~ Y + W + Z ~ W + Z ~ Y`. The restrictions of this equivalence to the two copies of `Y` are the required bisections: a finite union of compact open bisections with disjoint sources and disjoint ranges is a compact open bisection. QED

**2. Prefix replacement.** For a finite binary word `p = p_1...p_k` let `g_p = g_{p_1} ... g_{p_k}`. This is a bisection with source `Y`, and for every complete prefix code `P` the ranges of the `g_p`, `p` in `P`, partition `Y`.

*One factor.* Let an element `v` of V be given by a table `p_i -> a_i`. Let it act on `Y` by the bisections `g_{a_i} g_{p_i}^{-1}`. Refining a row, `p_i -> a_i` into `p_i c -> a_i c` for `c = 0, 1`, does not change the union of these bisections. Outside `Y` let `v` act as the identity. So the action does not depend on the table, and it is a homomorphism from V to `[[G_1]]`.
It is injective: if `v` is not trivial, some table for `v` has a row with incomparable `p_i` and `a_i`, and then the range of `g_{p_i}` is moved to a disjoint nonempty set.

*Two factors.* Let `Y_1, g_p` belong to `G_1` and `Y_2, g'_q` to `G_2`. Let an element of 2V with rows `(p_i, q_i) -> (a_i, b_i)` act on `Y_1 x Y_2` by the bisections `g_{a_i} g_{p_i}^{-1} x g'_{b_i} g'_{q_i}^{-1}`, by the identity on the units of `G_3`, and by the identity outside `Y_1 x Y_2`. As before this is an injective homomorphism from 2V to `[[G]]`.
(Refinements cut one of the two coordinates. Any two partitions into bricks have a common refinement obtained by such cuts.)

**3. The image is in `A(G)`.** Choose three disjoint bricks that do not cover the square. The canonical replacements between them form a multisection of degree 3, also after multiplying with the units of `G_3`. So the 3-cycle of these bricks lies in `A(G)`. `A(G)` is normal in `[[G]]`, so its intersection with the image of 2V is a normal subgroup of this image that is not trivial. Since 2V is simple, the image lies in `A(G)`. For V the argument is the same. This proves 1 and the statement on one factor.

**4. Minimal and effective factors.** The orbit of a point in the product is the product of the orbits, so `G` is minimal. The unit space of `G` is a Cantor set. For second countable groupoids as in the setting, effective means that the units with trivial isotropy group are dense. The set of these units in `G` is the product of the corresponding sets, so it is dense, and `G` is effective. (For groupoids that are not second countable argue directly: a compact open bisection in the isotropy
of the product is a union of products of nonempty compact open bisections, each in the isotropy of its factor, so it consists of units.) By Nekrashevych's theorem `A(G)` is simple. It contains 2V, so Corollary 2 of `total-collapse-holds-for-every-matrix-ideal` applies. `[[G]]` contains `A(G)`, and being hyperlinear, sofic or MF passes to subgroups. QED
