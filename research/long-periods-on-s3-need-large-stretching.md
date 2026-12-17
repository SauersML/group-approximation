---
rg: 2
id: long-periods-on-s3-need-large-stretching
kind: claim
title: "A free circle action on the three-sphere with bounded geometry has a bounded period, and one closed turn over a small disc takes only a short time"
distinct_from:
  hopf-conjugates-with-all-fibres-long: "that makes all fibres long with no bound on the derivatives; this shows that the derivatives must then grow"
---

**Setting.** `X` generates a free circle action of period `P` on a three-manifold with quotient a surface `B`. `t` is a 1-form with `t(X) = 1`, `|dt| <= L` and `|X| <= 2`. Every unit vector of `B` has at every point above it a lift `e` with `t(e) = 0` and `|e| <= C`. The form `t` need not be invariant.

**Theorem A.** If the manifold is `S^3` and `B` is the round sphere of area 1, then `P <= L C^2 exp(c L C)` with a universal constant `c`. The value `c = 2` will do.

**Theorem B.** Let `B` be any surface, and suppose that the flow for the time `T'` preserves `t`. Let `D` be a region of `B` that is star-shaped about a centre, with radius at most `d` and area `a`. Let `c` be a closed curve over `D` with `t(c') = 1` that projects once around the edge of `D`, whose length is `q`, and that is contractible over `D`. Then its duration `y` satisfies

    y <= L C^2 a exp(2 L C d) + L C T' q.

**In words.** Uniform constants and periods that go to infinity would give a flat circle bundle over the sphere with Euler number 1, and over a simply connected base there is none.

**For comparison.** On quotients of the universal cover of `SL_2(R)`, such as the Brieskorn sphere `Sigma(2,3,7)`, there are circle actions in bounded geometry whose periods go to infinity and that converge to the horocycle flow. Their base is not simply connected.

**Use.** Theorem A ends the first attempt to build a minimal flow on `S^3` as a limit of circle fibrations, and Theorem B is used in the third, see `three-sphere-has-a-minimal-flow`.

**Status.** Proved by hand by an AI agent and read by another one. No human expert has read it. No search for earlier sources was made, and nothing is claimed about novelty. The comparison with `Sigma(2,3,7)` is not proved here.
