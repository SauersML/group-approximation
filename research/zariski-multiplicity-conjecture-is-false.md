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

**Theorem with multiplicities two and three** (an earlier paper of OpenAI, the second source below). There are an integer `N > 3` divisible by eight, reduced polynomials `f_1` and `f_2` in `N` variables with real coefficients, each weighted
homogeneous for positive rational weights and each with an isolated critical point at the origin, and a homeomorphism between neighbourhoods of the origin of `C^N` that fixes the origin and carries the zero set of `f_1` onto the zero set of
`f_2`. The multiplicity of `f_1` is 2 and that of `f_2` is 3. The number `N` is not claimed to be the smallest.

**What it gives us.**

- *The two germs cannot be joined by a deformation with constant Milnor number.* This follows from the theorem of Fernández de Bobadilla
  and Pełka that the multiplicity is constant along such deformations; the paper says so.
- *Contact geometry sees the difference.* An isolated germ becomes a polynomial after a holomorphic change of coordinates. Such a change
  keeps the multiplicity, and up to a contactomorphism of the small spheres it also keeps the link (interpolate between the two squared
  distance functions and use Gray's theorem). By McLean's theorem two isolated polynomial singularities have the same multiplicity if some contactomorphism of the small spheres carries
  one link to the other. So no such contactomorphism exists here, although the links are equivalent topologically.
- *Arnold's corank is not a topological invariant.* The corank at a critical point is `N` minus the rank of the matrix of second derivatives. It is less than `N` for `f_1`, which has multiplicity two, and equal to `N` for `f_2`, which has
  multiplicity three. So the answer to the question of Arnold, as the paper quotes it from Sampaio, is no.
- *Topological right equivalence.* By a corollary of the second paper `f_1 = f_2 o h` for some homeomorphism `h` between neighbourhoods of the origin. So neither the multiplicity nor its parity is an invariant of function germs up to such
  equivalence.
- *Milnor fibres of initial forms.* The germs `f_1 + t^2` and `f_2 + t^2` in one more variable are also topologically right equivalent, but the fibre of the lowest homogeneous part of the first is connected, and that of the second, `t^2 = 1`, has two
  components. This disproves a conjecture of Budur, Fernández de Bobadilla, Lê and Nguyen; the paper says so.

**What it does not say.** For curves in the plane the answer is yes (Zariski). The case of three variables is not treated in either paper.

Source: OpenAI, *Ambiently homeomorphic isolated hypersurface germs in C^4 with multiplicities four and five*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Ambiently-homeomorphic-isolated-hypersurface-germs-in-C4-with-multiplicities-four-and-five-September-27-2026

Source for multiplicities two and three: OpenAI, *Ambiently homeomorphic isolated hypersurfaces of multiplicities two and three*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Ambiently-homeomorphic-isolated-hypersurfaces-of-multiplicities-two-and-three-September-24-2026
