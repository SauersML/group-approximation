---
rg: 2
id: anderson-model-ac-spectrum-weak-disorder
kind: claim
title: "For d >= 3 and weak disorder, the Anderson model on Z^d with uniform site potentials almost surely has purely absolutely continuous spectrum in a fixed energy interval (OpenAI)"
distinct_from:
  planar-anderson-model-is-pure-point: "there the dimension is two and the whole spectrum is pure point at every disorder; here the dimension is at least three and the spectrum in one interval is absolutely continuous at weak disorder"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Absolutely Continuous Spectrum for Weak-Disorder Anderson Models in Dimensions at Least Three*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolutely-Continuous-Spectrum-for-Weak-Disorder-Anderson-Models-in-Dimensions-at-Least-Three-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `d >= 3`, and let `V_x`, for `x` in `Z^d`, be independent random numbers, uniform on `[-1, 1]`. For `λ > 0` let `H_λ` be the operator on `ℓ^2(Z^d)` that sends `ψ` to the function `-Σ_{|y - x| = 1} ψ(y) + λ V_x ψ(x)`. There are a number `λ_d > 0` and a nonempty open interval `I_d`, a little above `-2d`, such that for every fixed `λ` with `0 < λ < λ_d` the following holds almost surely: `I_d` lies in the spectrum of `H_λ`, and on
the spectral subspace of `I_d` all spectral measures are absolutely continuous. So there are no eigenvalues in `I_d` and no singular continuous part. The interval does not depend on `λ`.

**Localized states at the same disorder.** Corollary 1.2 of the paper: for the same `d` and `λ` there is also an interval `(-2d - λ, -2d - λ + δ)` with `δ > 0` at the lower end of the spectrum in which, almost surely, the spectrum is pure point with exponentially decaying eigenfunctions. This part rests on a localization theorem of Elgart and Klein.

**The question it answers.** The question for a purely absolutely continuous energy range in Problem 1 of Simon's list, for this model. On the Bethe lattice such spectrum was known at weak disorder (Klein; Aizenman and Warzel).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Where the absolutely continuous spectrum ends (the mobility edge), and whether waves spread by diffusion (Simon's Problem 3): the paper says that it does not settle them. It gives no numerical value for `λ_d`.
