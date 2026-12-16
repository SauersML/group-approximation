---
rg: 2
id: semialgebraic-germ-groups-are-sofic
kind: claim
title: The germs at infinity of the semialgebraic or globally subanalytic functions that tend to infinity form a bi-orderable sofic group under composition; the same holds in every polynomially bounded o-minimal expansion of the real field
---

**Theorem.** Let 𝓡 be a polynomially bounded o-minimal expansion of the ordered field of real numbers, and let 𝓖 be the group of germs at +∞ of the definable functions f with f(x) → +∞, under composition. Then 𝓖 is sofic, and so hyperlinear. The subgroup 𝓚 of all f with f(x)/x → 1 is locally residually nilpotent: every finitely generated subgroup of 𝓚 is residually nilpotent, and so residually finite. In particular Thompson's group F does not embed in 𝓖.

**Examples.** All semialgebraic functions, such as x³, x + √x or the inverse of x³ + x; all globally subanalytic functions; both together with all real powers x^r. Since 1/x is definable, the theorem also covers germs at a point from one side: the increasing definable functions near 0 with f(0+) = 0, under composition.

**Why it is of interest here.** 𝓖 is bi-orderable: put f < g if f(x) < g(x) for all large x. This is a total order, since a definable function has a constant sign near infinity, and it is invariant from both sides, since all functions in 𝓖 are increasing near infinity and tend to +∞. For left-orderable and for locally indicable groups there are examples that no matrices imitate (`left-orderable-group-that-is-not-hyperlinear`, `locally-indicable-group-that-is-not-hyperlinear`). For bi-orderable groups we know no example. The theorem gives a natural class of bi-orderable groups in which there is none.

**The idea.** Measure how close f is to the identity by the depth d > 0 with f(x) − x of the size x^(1−d). Depths add up in commutators. So in a finitely generated group of functions close to the identity, long commutators are as close to the identity as one likes, and only the identity has infinite depth. What remains, the leading term a·x^r, lives in a metabelian group.

**The next border: exponential growth.** In a structure that contains the exponential function the depths no longer add up. For f(x) = x + e^(−x) and g(x) = x + 1 the difference f(g(x)) − g(f(x)) = (e^(−1) − 1)·e^(−x) has the same size as f(x) − x. (This pair itself is harmless: conjugating by the exponential function turns it into x·e^(1/x) and e·x, which are globally subanalytic near infinity.) And 𝓚 is no longer locally residually nilpotent: x + log 2 and log(e^x + 1) are in 𝓚, and they generate the Baumslag–Solitar group BS(1,2), because conjugation by the exponential function turns them into 2x and x + 1. This example is due to the referee ga-actions-ref-24. If every germ has a level, as in the real exponential field, then 𝓖 maps to ℤ by the level, and the kernel is the increasing union of the conjugates of 𝓚 by the iterated exponential functions. So 𝓖 is sofic if and only if 𝓚 is. We do not know whether it is. Both are hyperlinear, by another method: `exponential-germ-groups-are-hyperlinear`.

**Known before.** The group 𝓖 is studied as an ordered group by Bagayoko ([arXiv:2402.00549v3](https://arxiv.org/abs/2402.00549v3)), where the homomorphism to the leading terms and its kernel 𝓚 also occur. For power series x + a₂x² + … under substitution residual nilpotence is due to Johnson (*The group of formal power series under substitution*, J. Austral. Math. Soc. 45 (1988), Proposition 3), and Cerveau and Déserti ([arXiv:2206.09652v2](https://arxiv.org/abs/2206.09652v2), Theorem B) show that finitely generated groups of germs of analytic diffeomorphisms are residually finite; for both we have read only excerpts. The step from there to the theorem is short.

**Earlier work.** Four web searches on 2026-12-16, excerpts only, gave no earlier statement on soficity of these groups. The search is incomplete.
