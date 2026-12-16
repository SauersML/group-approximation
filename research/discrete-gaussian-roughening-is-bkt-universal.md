---
rg: 2
id: discrete-gaussian-roughening-is-bkt-universal
kind: claim
title: "Integer Gaussian heights on Z^2 with symmetric finite range have a free field limit from the roughening temperature on, where the effective temperature is 8 pi v_J^2 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*BKT universality for height and planar spin fields*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/BKT-universality-for-height-and-planar-spin-fields-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `J` be a finite set of nonzero vectors in `Z^2` that contains the four unit steps and is invariant under the rotations and reflections of the square. Heights `σ_x` in `2πZ` have a weight `exp(-(1/(4β|J|)) Σ_x Σ_{y in J} (σ_{x+y} - σ_x)^2)` with temperature `β > 0`. Let `v_J^2` be the sum of `y_1^2` over `J` divided by `2|J|`, where `y_1` is the first coordinate of `y` (so `v_J^2 = 1/4` for the four unit steps), and let `β_c(J)` be the least `β` from which on the variance of `σ_0`, with heights 0 outside a box, is unbounded in the size of the box. Then:

- `0 < β_c(J) < ∞`, and at `β_c(J)` itself the variance is unbounded.
- For `β >= β_c(J)` the heights on the discrete torus of side `L^N`, for a suitable integer `L`, with their mean subtracted, converge in law as `N -> ∞` to `√(β_eff(J, β)) / v_J` times the Gaussian free field on the unit torus, where `β_eff(J, β)` is a positive number. By Theorem 3.8 of the paper the same holds along every increasing sequence of side lengths.
- At the transition `β_eff(J, β_c(J)) = 8π v_J^2`. This number is the same for all `J` in units of `v_J^2`. For `β` above it, `β_eff` is differentiable, and its slope at the transition is infinite.

**Planar spins at low temperature.** Theorem 1.2 of the paper: for the XY model and the Villain model on `Z^2` in a square with fixed boundary angle, at every sufficiently large fixed inverse temperature, the spin field `exp(iθ)`, suitably scaled, converges in law to the imaginary exponential of a Gaussian free field.

**The question it answers.** Conjecture 1.3 of Bauerschmidt, Park and Rodriguez for sufficiently spread-out interactions, with the remark after it for every finite range. The universal value belongs to the picture of Berezinskii, Kosterlitz and Thouless. That there is such a transition was proved by Fröhlich and Spencer for several lattice models; the Gaussian limit was known at sufficiently high temperature (Bauerschmidt, Park and Rodriguez). For a class of nearest-neighbour height models on the square lattice Lammers had proved that the variance grows at least like a logarithm throughout the rough phase, and that the set of rough models is closed.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The limit of the spin field of the Villain model at its own transition temperature: the paper says that it does not assert it. For the XY model a later paper has such a limit, according to its abstract with the help of theorems from companion papers: OpenAI, [*The Critical Spin Field of the Planar XY Model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Critical-Spin-Field-of-the-Planar-XY-Model-October-5-2026/paper.pdf), 5 October 2026. We have read only the abstract.
