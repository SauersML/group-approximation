---
rg: 2
id: affine-four-space-cancellation-fails-over-c
kind: claim
title: "An explicit complex algebra of dimension four is not a polynomial ring, but becomes the polynomial ring in five variables when one variable is added (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*An explicit failure of complex affine-space cancellation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-explicit-failure-of-complex-affine-space-cancellation-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** Let `P = C[p, s, u, F, J]`, `x = s^2 + u^3 + p^2 F`, `H = x^2 F - (1 + 2sx) J - p^2 J^2 - pu` and `A = P/(H)`. Then `A[w]` is isomorphic to the polynomial ring `C[X_1, ..., X_5]`, but `A` is not isomorphic to `C[X_1, ..., X_4]`. Moreover `H` is not a coordinate of `P`
(a member of some set of free polynomial generators of the ring), but it is a coordinate of `P[w]`.

**The question it answers.** Zariski's cancellation problem for affine space over the complex numbers, and the stable coordinate conjecture. Cancellation holds for the line (Abhyankar, Heinzer and Eakin) and for the plane (Fujita; Miyanishi and Sugie). In positive characteristic it fails in all dimensions at least three (Gupta).

**What it gives us.** An invariant of rings that does not change when a polynomial variable is added cannot recognise polynomial rings, and here is an explicit test case. For example `A` is regular, since `A[w]` is, so its algebraic K-groups are those of `C`, and the space of its complex points is contractible.

**What it leaves open.** Dimension three over the complex numbers, and as far as this example goes also each dimension above four: adding variables to it gives nothing, since `A[w]` is a polynomial ring.
