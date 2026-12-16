# What genus 2 has that genus 3 lacks

*An open problem about symmetries of surfaces is solved for surfaces with at most two holes (a torus must have at least one point removed). This page shows on what the known answers rest, and what is missing for three holes.*

![Left: a spiral loop on a sphere with six points, with winding numbers 0 to 5. Right: the half turn keeps the curves of a surface of genus 2 and moves a curve of a surface of genus 3](genus-2-and-3.svg)

**The question.** Take a surface `S` with `g` holes. Points may be removed from it; from the torus at least one must be. Its mapping class group `Mod(S)` consists of the ways to map `S` to itself, where two ways count as the same if one can be deformed into the other. Finite coverings of `S` give finite pictures of this infinite group. Ivanov asked whether every finite picture of `Mod(S)` can be seen in a finite covering. This is the *congruence subgroup property*. The answer is yes for `g = 0` (Diaz, Donagi and Harbater), `g = 1` (Asada) and `g = 2` (Boggi). For `g >= 3` nobody knows. (For the torus without removed points the answer is no: its coverings show only the matrices of `SL_2(Z)` modulo `n`, and this group has other finite pictures.)

**A test.** Mark a point `x` on `S`. Pushing `x` once along a loop `a` gives an element of the mapping class group `Mod(S,x)` of the marked surface. The property holds if one loop `a` has the following feature: in the group of all limits of finite pictures of `Mod(S,x)`, only the limits of powers of `a` commute with `a`. We then say that `a` is *alone*.

**No holes: a spiral is alone.** Take a sphere without `n` points and a spiral that winds around them `0, 1, 2, ..., n-1` times. The proof forgets the points one after the other. When a point is forgotten, what could still commute with the spiral lies in the group of a hyperbolic 3-manifold, and for these groups finite pictures are known to be good enough (Hamilton, Wilton and Zalesskii, with Agol and Wise). At the end three points are left. A sphere without three points has no mapping classes except 1, if the points stay in place, and one only checks that the spiral is not a power of another loop.

**One hole: almost the same loop.** A torus is a double cover of the sphere with four branch points. The spiral with winding numbers `0, 1, 2, 3` gives a loop on the torus without a point, and this loop is alone too.

**Two holes: the half turn.** Forgetting points works for every number of holes, but it needs a point to forget. A closed surface has none. For two holes the half turn in the picture helps. It keeps every simple closed curve, so it commutes with every mapping class. So `Mod(S)` is, up to the half turn itself, a mapping class group of the sphere with six points, and there the property is known. But coverings of the sphere without the six points can show more than coverings of `S`. One has to prove that nothing is lost, and there the half turn is used a second time: in the relevant groups only the half turn itself and 1 commute with it. This is Boggi's proof. It looks at all loops together.

**Three holes: the middle hole.** The half turn still exists, but it moves the curve above the middle hole to the curve below it, and these are different. No symmetry of the surface commutes with all mapping classes, not even with a part of finite index. For those mapping classes that do commute with the half turn, the property still holds, for every number of holes (Boggi). For all the others both tools are missing: there is no point to forget, and no symmetry that makes the surface a sphere.

| Holes | Last surface, when all points that can be forgotten are gone | What settles it here | One loop alone? |
|---|---|---|---|
| 0 | sphere without 3 points | no mapping classes except 1 | yes, a spiral |
| 1 | torus without 1 point | the half turn, also after `x` is marked | yes, from a spiral |
| 2 | closed surface | the half turn, but only before `x` is marked | not known to us |
| 3 and more | closed surface | not known | not known to us |

**Two questions.**

1. Is there a loop on the closed surface with two holes that is alone? The property itself is known there, so this tests the method and not the property.
2. What could take the place of the half turn for three holes? A map from a part of finite index in `Mod(S,x)` onto a free group, which does not send the loop `a` to 1, would be a start. But a conjecture of Ivanov implies that for three or more holes there is no map onto a free group at all.

**Exact statements and proofs.** [one-spiral-loop-settles-congruence-in-genus-0-and-1](../../research/one-spiral-loop-settles-congruence-in-genus-0-and-1.md), with sources and credits; the test in general: [csp-for-mcgs-is-conjugacy-in-finite-quotients](../../research/csp-for-mcgs-is-conjugacy-in-finite-quotients.md). A conditional theorem of Wilton is discussed there: its assumption, that all hyperbolic groups are residually finite, is false by a preprint of OpenAI of September 2026.

**Status.** 16 December 2026. One AI agent has checked the proofs, no human expert has. That one filling loop is enough, under a condition of this kind, is an idea of Kent. The explicit loops may be known; we found no earlier source in two short searches.
