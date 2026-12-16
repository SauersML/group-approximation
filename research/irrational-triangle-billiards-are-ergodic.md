---
rg: 2
id: irrational-triangle-billiards-are-ergodic
kind: claim
title: "The billiard flow in a triangle is ergodic as soon as one angle is an irrational multiple of pi (OpenAI)"
---
**ESTABLISHED (literature import)** by `irrational-triangle-billiards-are-ergodic-via-openai`. The theorem is due to
OpenAI, [*Ergodicity of triangular billiards with an irrational angle*](https://github.com/openai/math/tree/main/preprints/Ergodicity-of-triangular-billiards-with-an-irrational-angle-September-25-2026), 25 September 2026.

**In plain words.** A ball rolls without friction on a triangular table and bounces off the sides. If one of the angles is not a
rational part of the half turn, then almost every path fills the table evenly, in all places and in all directions.

**Statement.** Let `Q` be the interior of a nondegenerate Euclidean triangle with angles `alpha`, `beta`, `gamma`, at least one of
them an irrational multiple of `pi`. Then the unit-speed billiard flow on `Q x S^1` is ergodic for the normalized product of area
and angle. (Paths that hit a corner are discarded; they form a null set.)

Consequence (their Corollary 7): for the Laplacian on such a triangle, with Dirichlet or Neumann boundary conditions, almost all
eigenfunctions of every orthonormal eigenbasis become evenly distributed (quantum ergodicity).

**History, as told in the paper.** Kerckhoff, Masur and Smillie proved ergodicity for a dense G-delta set of tables, Vorobets for
explicit tables whose angles are extremely well approximated by rational ones, and Chaika and Forni weak mixing for a dense G-delta
set of polygons with any given number of sides. Numerical studies had raised doubts for some irrational triangles.

**What it gives us.** No page here depends on it yet. If all angles are rational, the flow is not ergodic, since every path has only
finitely many directions; so for triangles ergodicity is now completely decided.

**Stronger, in a later paper.** Under the same hypothesis the flow is even weakly mixing: `irrational-triangle-billiards-are-weakly-mixing` (OpenAI, 5 October 2026).

**Not said.** Nothing about mixing, unique ergodicity or periodic paths. Other polygons are not treated in the theorem.
