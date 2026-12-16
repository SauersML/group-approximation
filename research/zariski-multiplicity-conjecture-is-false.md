---
rg: 2
id: zariski-multiplicity-conjecture-is-false
kind: claim
title: Two hypersurface germs in complex four-space with the same embedded topology have multiplicities four and five (OpenAI)
---

**ESTABLISHED (literature import)** by `zariski-multiplicity-conjecture-is-false-citation`. The result is OpenAI's, not ours.

The *multiplicity* of a reduced holomorphic function germ `f` at the origin of `C^N` is the least degree of a nonzero term of its power series.

**Theorem.** There are reduced convergent function germs `f_4` and `f_5` at the origin of `C^4`, each with an isolated critical point there, of
multiplicities 4 and 5, and a homeomorphism between neighbourhoods of the origin that fixes the origin and carries the zero set of `f_4`
onto the zero set of `f_5`.

So the answer to Zariski's question of 1971, whether the embedded topology of a hypersurface germ determines its multiplicity, is no.

**What it gives us.**

- *The two germs cannot be joined by a deformation with constant Milnor number.* This follows from the theorem of Fernández de Bobadilla
  and Pełka that the multiplicity is constant along such deformations; the paper says so.
- *Contact geometry sees the difference.* An isolated germ becomes a polynomial after a holomorphic change of coordinates. Such a change
  keeps the multiplicity, and up to a contactomorphism of the small spheres it also keeps the link (interpolate between the two squared
  distance functions and use Gray's theorem). By McLean's theorem two isolated polynomial singularities have the same multiplicity if some contactomorphism of the small spheres carries
  one link to the other. So no such contactomorphism exists here, although the links are equivalent topologically.

**What it does not say.** For curves in the plane the answer is yes (Zariski). The case of three variables is not treated in the paper.

Source: OpenAI, *Ambiently homeomorphic isolated hypersurface germs in C^4 with multiplicities four and five*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Ambiently-homeomorphic-isolated-hypersurface-germs-in-C4-with-multiplicities-four-and-five-September-27-2026
