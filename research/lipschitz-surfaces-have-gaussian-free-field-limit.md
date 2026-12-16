---
rg: 2
id: lipschitz-surfaces-have-gaussian-free-field-limit
kind: claim
title: "Random Lipschitz functions on the triangular lattice, real or integer, have a Gaussian free field as scaling limit, and for one boundary height the zero line of the real ones tends to SLE(4) (OpenAI)"
---

**ESTABLISHED (literature import)** by `lipschitz-surfaces-have-gaussian-free-field-limit-citation`. The result is OpenAI's, not ours.

Let `D` be a bounded smooth simply connected domain in the plane whose boundary is cut by two marked points into arcs `A+` and `A-`, and let `D_n` be simply connected polygons of the triangular lattice, mesh tending to 0, whose marked boundaries converge uniformly to that of `D`. Let `GFF` be the Gaussian free field on `D` with boundary value 0, with the inverse of the negative Laplacian as covariance.

**Theorem (real heights).** For `0 < s <= 1/2` choose uniformly, in the sense of volume, a real function `h` on the vertices of `D_n` with `h = s` on `A+`, `h = -s` on `A-`, and difference at most 1 between neighbours. There are constants `s` in `(0, 1/2]` and `c > 0`, independent of `D` and the marked points, such that for this `s`:

- `(h - E h)/c` converges in law to `GFF`, as random distributions;
- the line on which `h`, extended linearly over the triangles, is zero and which joins the marked points converges in law to chordal `SLE(4)`, for the uniform distance of curves up to change of parameter.

**Integer heights.** Two more papers have the field limit, without the line:

- [*The Gaussian free-field limit of integer Lipschitz heights with two-arc boundary data*](https://github.com/openai/math/tree/main/preprints/The-Gaussian-free-field-limit-of-integer-Lipschitz-heights-with-two-arc-boundary-data-October-6-2026), 6 October 2026: odd integers, uniform, values `1` on `A+` and `-1` on `A-`, differences of neighbours `0` or `2` in absolute value.
- [*Gaussian free-field limits of weighted integer Lipschitz heights*](https://github.com/openai/math/tree/main/preprints/Gaussian-free-field-limits-of-weighted-integer-Lipschitz-heights-October-6-2026), 6 October 2026: integers, 0 at the boundary, differences at most 1, probability proportional to `x` to the number of pairs of neighbours with different heights, for every fixed `x` with `1/sqrt(2) <= x <= 1`; here the approximating lattice domains must lie inside `D`.

**What it does not say.** The constants `s` and `c` are given only through a coefficient without a closed form. For real heights the limit of the line is claimed only for this one value `s`; the limit of the field is claimed, in the abstract and in a separate theorem of the paper, for the other values `s` in `(0, 1/2]` as well.

Source: OpenAI, *Uniform real Lipschitz surfaces on the triangular lattice*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Uniform-real-Lipschitz-surfaces-on-the-triangular-lattice-October-6-2026
