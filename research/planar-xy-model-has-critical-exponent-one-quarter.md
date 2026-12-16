---
rg: 2
id: planar-xy-model-has-critical-exponent-one-quarter
kind: claim
title: "At the critical temperature of the nearest-neighbour XY model on the square lattice the correlation of two spins in one row decays like their distance to the power -1/4 + o(1) (OpenAI)"
---
**ESTABLISHED (literature import)** by `planar-xy-model-critical-exponent-via-openai`. The theorem is due to
OpenAI, [*The critical correlation exponent of the planar XY model*](https://github.com/openai/math/tree/main/preprints/The-critical-correlation-exponent-of-the-planar-XY-model-September-24-2026), 24 September 2026.

**In plain words.** Put a small compass needle on every crossing of a square grid; neighbours like to point in the same direction, and heat disturbs them. If it is warm, far needles know almost nothing of each other. If it is cold, their agreement decays slowly, like a power of the distance. Berezinskii, Kosterlitz and Thouless predicted this change and also the power just at
the change: one quarter. The power is now proved.

**Statement.** On the box `[-L, L]^2` of the square lattice choose angles `a_x` with density proportional to `exp(b * sum cos(a_x - a_y))`, where the sum is over all pairs of neighbours, each taken once. Let `C_b(n)` be the limit, for `L` to infinity, of the expectation of `cos(a_0 - a_(n,0))`. Let `m(b)` be the limit of `-(1/n) log C_b(n)`, and `b_c` the infimum of all `b > 0` with `m(b) = 0`. Then
`log C_b(n) / log n` tends to `-1/4` for `b = b_c`.

**History, as told in the paper.** McBryan and Spencer had upper bounds by powers. Froehlich and Spencer proved that for low temperature the decay is slow. Van Engelenburg and Lis proved that for each `b` one has either exponential decay or a lower bound by a power, and `C_b(n) >= 1/(8n)` for `b = b_c`. Lammers related the model to random surfaces with integer heights; that approach also has roots in work of Aizenman,
Harel, Peled and Shapiro.

**What it gives us.** No page here depends on it yet. The finer form at `b = b_c`, with a factor `(log n)^(1/8)`, has its own page, `critical-xy-correlation-has-a-log-correction`; how fast the correlation length grows as `b` tends to `b_c` from below is in `xy-correlation-length-essential-singularity`.

**Not said.** The theorem is about two points in the same row or, by symmetry, in the same column. It has `n^(-1/4 + o(1))` and not the finer form. The finer form, a positive constant times `n^(-1/4) (log n)^(1/8)`, is in a later preprint, OpenAI, [*The critical logarithmic correction for the planar XY model*](https://github.com/openai/math/tree/main/preprints/The-critical-logarithmic-correction-for-the-planar-XY-model-October-5-2026), 5 October 2026; see `critical-xy-correlation-has-a-log-correction`. The value of `b_c` is not given either.
