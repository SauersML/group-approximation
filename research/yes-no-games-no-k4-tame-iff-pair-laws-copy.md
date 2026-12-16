---
rg: 2
id: yes-no-games-no-k4-tame-iff-pair-laws-copy
kind: claim
title: All graphs without a K_4 minor are tame if and only if the three pair laws of three symmetries can always be copied into matrices
distinct_from:
  pair-laws-of-three-symmetries-have-matrix-models: that is the open statement on three symmetries; this shows that it is equivalent to a statement on games.
  yes-no-games-without-3-sun-split-k4-are-tame: that treats graphs that are glued from triangles along at most two sides each, without any open statement.
---

Yes/no games and tame graphs are defined in `yes-no-games-tame-graphs-are-minor-closed`. For `m ≥ 1` let the *sun* `S(m)` be a triangle `A, B, C` together with `m` further vertices for each side of the triangle, each joined to the two ends of that side. So `S(1)` is the 3-sun, and `S(m)` has `3 + 3m` vertices.

## Statement

The following are equivalent.

1. The open statement `pair-laws-of-three-symmetries-have-matrix-models` is true.
2. Every graph without a `K_4` minor is tame.
3. All suns `S(m)`, `m ≥ 1`, are tame.

**What it says.** Among the graphs without a `K_4` minor, the suns are the only thing to understand, and the question about them is exactly a question about three symmetries: can matrices copy the joint laws of all three pairs at once? If the answer is no, then some sun is a graph on which infinite entanglement wins.

**What it does not say.** It does not decide the 3-sun alone. If the 3-sun is tame, larger suns can still fail.

**Status of novelty.** No earlier version is known to us. The searches of 2026-12-16 are listed in `yes-no-games-tame-graphs-are-minor-closed`; there was no separate search for this statement.
