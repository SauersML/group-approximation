---
rg: 2
id: nonhyperlinear-groups-with-few-relators-proof
kind: route
title: "Embed one finitely presented torsion-free nonhyperlinear group in the two universal groups"
target: nonhyperlinear-groups-with-few-relators
requires:
  - fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three
  - universal-fp-group-with-thirteen-relators
  - universal-torsion-free-group-with-26-relators
---

Let `P` be the finitely presented torsion-free group of the first required claim. It is not hyperlinear. It embeds in both universal groups. Subgroups of hyperlinear groups are hyperlinear, so neither universal group is hyperlinear. Sofic groups are hyperlinear.

**Two generators in the torsion-free case** (Higman--Neumann--Neumann). Let `U = <g_1, …, g_n | R>` be torsion-free with `|R| = r`. In `U * F(a,b)` the elements `a, b^(-i) a b^i` (`1 ≤ i ≤ n`) freely generate a subgroup, and so do `b, g_i a^(-i) b a^i`: the map that kills `U` sends the second family to a free family. So

`V = < U * F(a,b), t | t^(-1) a t = b, t^(-1) b^(-i) a b^i t = g_i a^(-i) b a^i (1 ≤ i ≤ n) >`

is an HNN extension of a torsion-free group. It contains `U` and is torsion-free. Its `n+1` new relations express `b` and `g_1, …, g_n` through `a` and `t`. Eliminating these `n+1` generators with these relations leaves the generators `a, t` and the `r` relators from `R`. Take `n = 8`, `r = 26`. ∎
