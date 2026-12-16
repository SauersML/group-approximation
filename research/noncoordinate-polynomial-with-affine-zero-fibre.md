---
rg: 2
id: noncoordinate-polynomial-with-affine-zero-fibre
kind: claim
title: "In dimension four a polynomial can have affine space as its zero set without being a coordinate in any system of polynomial coordinates (OpenAI)"
---
**ESTABLISHED (literature import)** by `noncoordinate-polynomial-affine-zero-fibre-via-openai`. The theorem is due to
OpenAI, [*An explicit noncoordinate polynomial with affine three-space zero fibre*](https://github.com/openai/math/tree/main/preprints/An-explicit-noncoordinate-polynomial-with-affine-three-space-zero-fibre-September-24-2026), 24 September 2026.

**In plain words.** Bend a flat hyperplane in space by an algebraic change of coordinates. Its equation gets complicated, but it can be
bent back. The question was whether every surface that is a copy of flat space inside flat space arises in this way. In the plane yes; from
dimension four on, no.

**Statement.** There is an explicit polynomial `F` in four variables over the complex numbers such that `C[h, u, v, w]/(F)` is isomorphic
to a polynomial ring in three variables, but `F` is not a coordinate: no polynomial automorphism of `C^4` takes it to a variable. In
fact the gradient of `F` vanishes at a point outside the zero set, which never happens for a coordinate. The same is true in every
dimension `n >= 4`.

**History, as told in the paper.** This is the Abhyankar--Sathaye conjecture. For `n = 2` it is true (Abhyankar and Moh; Suzuki).
Positive results exist for polynomials of special form (Sathaye, Russell, Kaliman, Venereau and Zaidenberg, Maubach and others).
Shpilrain and Yu used points with zero gradient to tell embeddings apart, and asked whether the gradient can vanish anywhere if the
zero set is affine space. Here it does.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper does not treat three variables. Only the zero set is shown to be affine space; the set `F = -1` is singular. By
OpenAI's list, a polynomial in four variables for which all these sets are affine spaces, and which is still no coordinate, is in a
later paper (*A stable coordinate that is not a coordinate in four variables*, 5 October 2026). We have not read it.
