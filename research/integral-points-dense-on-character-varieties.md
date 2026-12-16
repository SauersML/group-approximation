---
rg: 2
id: integral-points-dense-on-character-varieties
kind: claim
title: "On the SL_r character variety of every complex curve the points over the integers of one number field are Zariski dense (OpenAI)"
---
**ESTABLISHED (literature import)** by `integral-points-dense-on-character-varieties-via-openai`. The theorem is due to
OpenAI, [*Integral points on character varieties of curves*](https://github.com/openai/math/tree/main/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026), 25 September 2026.

**In plain words.** The ways to write the fundamental group of a surface in matrices of determinant one form a space of their own.
On this space there are special points, given by matrices with algebraic integers as traces. Already those that
belong to one suitable number field are so many that every polynomial equation which holds for all of them holds everywhere.

**Statement.** Let `X` be a smooth connected complex algebraic curve, `r >= 1`, and `M` the `SL_r` character variety of `pi_1(X)`,
with its natural model over the integers. There is a number field `L` with ring of integers `O_L` such that `M(O_L)` is Zariski dense
in `M`. The same holds with conditions at the punctures: if at each puncture a quasi-unipotent conjugacy class in `SL_r(C)` is
prescribed (all eigenvalues roots of unity, Jordan blocks allowed), then for a suitable finite extension `L` of the field of
the eigenvalues the points of `M(O_L)` that satisfy the conditions are Zariski dense in the locus they define, so in each of its
components.

Integral means here that the point extends to the model of the whole character variety. For a curve with punctures and without
conditions the statement is easy, since the group is free and `SL_r(Z)` is Zariski dense.

**History, as told in the paper.** The question is Litt's; Coccia and Litt have a conjecture for Chevalley groups. They proved the
case of `SL_2` and `PGL_2`, also for varieties of higher dimension; at the punctures of a curve they allow all algebraic integers as
traces, which is more than here. New are the ranks `r >= 3`, for curves.

**What it gives us.** For the group of a closed surface of genus at least one: the semisimple representations into `SL_r(C)` whose
character has values in `O_L` are Zariski dense among all semisimple ones, with one field `L` for the given `r`.
No page here depends on it yet.

**Not said.** Varieties of dimension two and more are not treated; for `r = 2` they are covered by Coccia and Litt. The
boundary conditions are imposed on the complex representation, not modulo each prime.
