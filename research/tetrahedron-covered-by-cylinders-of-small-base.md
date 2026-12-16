---
rg: 2
id: tetrahedron-covered-by-cylinders-of-small-base
kind: claim
title: "A regular tetrahedron can be covered by finitely many infinite cylinders whose cross sections have total area less than half the area of its smallest orthogonal projection (OpenAI)"
---

**ESTABLISHED (literature import)** by `tetrahedron-covered-by-cylinders-of-small-base-citation`. The result is OpenAI's, not ours.

A cylinder in `R^3` is a set `B + R u`, where `u` is a unit vector and the base `B` lies in the plane perpendicular to `u`. For a convex body `K` let `P_u(K)` be the orthogonal projection to that plane.

**Theorem.** Every regular tetrahedron `K` is covered by finitely many cylinders `B_i + R u_i` with triangles as bases such that

    sum of area(B_i)  <  (1/2) min over u of area(P_u(K))        and        sum of area(B_i)/area(P_(u_i)(K))  <  1/2.

**What it gives us.**

- For covers of convex bodies in `R^3` by cylinders, half the area of the smallest projection is not a lower bound for the total area of the bases, and 1/2 is not a lower bound for the second sum.

**What it does not say.** The best lower bounds for the two sums, over all convex bodies, are not determined.

Source: OpenAI, *Finite triangular approximation of radial sweeps*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Finite-triangular-approximation-of-radial-sweeps-September-27-2026
