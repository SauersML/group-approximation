---
rg: 2
id: planar-anderson-model-is-pure-point
kind: claim
title: "The Anderson model on Z^2 with independent site potentials uniform on [-h, h] almost surely has pure point spectrum, for every h > 0 (OpenAI)"
distinct_from:
  anderson-model-ac-spectrum-weak-disorder: "there the dimension is at least three and the spectrum in one interval is absolutely continuous at weak disorder; here the dimension is two and the whole spectrum is pure point at every disorder"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Pure-Point Spectrum for the Two-Dimensional Anderson Model at Every Positive Disorder*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Pure-Point-Spectrum-for-the-Two-Dimensional-Anderson-Model-at-Every-Positive-Disorder-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `h > 0`, and let `v_x`, for `x` in `Z^2`, be independent random numbers, uniform on `[-h, h]`. Let `H` be the operator on `ℓ^2(Z^2)` that sends `u` to the function `Σ_{|y - x| = 1} u(y) + v_x u(x)`. Almost surely, `ℓ^2(Z^2)` has an orthonormal basis of eigenvectors of `H`. The spectrum is almost surely the interval `[-4 - h, 4 + h]`, and the eigenvalues are dense in it.

**The question it answers.** The planar localization problem in the form of Problem 2 of Simon's list. Known before were large disorder or extreme energies (Fröhlich, Martinelli, Scoppola and Spencer; Delyon, Lévy and Souillard; Aizenman and Molchanov), and energies near an edge of the spectrum (Ding and Smart).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Exponential decay of the eigenfunctions and dynamical localization: the paper says that it does not assert them. The theorem is for the uniform distribution.
