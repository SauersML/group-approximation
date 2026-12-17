---
rg: 2
id: positive-definite-repulsion-excess-is-convex
kind: claim
title: "For a classical gas with positive definite repulsion, the free energy beyond mean field is a convex functional of the density, and the gas never answers an outer field more strongly than mean field says"
---

**In plain words.** Mean-field theory replaces the forces between particles by an average force. That is usually an approximation. For a class of soft repulsive gases it is a rigorous bound, at every density: it overestimates how strongly the gas reacts, and it underestimates what it costs to disturb a pattern. So stability proved in mean field, against disturbances of any size, carries over to the true gas.

## Claim

Let `φ ≥ 0` be an even, integrable pair potential and `g = 1 - e^{-φ}`, with `g` positive definite. Example, in every dimension: `φ(x) = -log(1 - ε e^{-|x|²/a²})` with `0 < ε < 1`, where `g = ε e^{-|x|²/a²}`; on a torus take for `g` the periodic sum of this Gaussian, scaled so that its largest value is `ε`, and `φ = -log(1-g)`. Take a finite volume (a box or a torus), temperature 1, and an activity `e^{h(x)}` with bounded `h`. Let `P[h]` be the logarithm of the partition function, `ρ` the density of the Gibbs state, and `F[ρ] = sup_h (∫ hρ - P[h])` the free energy of a density. Put

    F_0[ρ] = ∫ (ρ log ρ - ρ) + (1/2) ∫∫ ρ(x) g(x-y) ρ(y).

**(a)** For all bounded `u`, `w`

    Var( Σ_x u(x) ) ≤ ∫ ρ (u - g*w)² + ∫ w (g*w),

and the best `w` gives `Var ≤ ⟨u, (ρ^{-1} + g)^{-1} u⟩`. This is the mean-field response at the true density.

**(b)** `E = F - F_0` is convex on bounded densities.

**(c)** `0 ≤ E[ρ] ≤ (1/2) ∫∫ ρ(x) (φ - g)(x-y) ρ(y)`.

**(d)** On a torus let `ρ_0` be the mean of `ρ` over a finite group of translations. Then `F[ρ] - F[ρ_0] ≥ F_0[ρ] - F_0[ρ_0]`.

Note that (b) also gives `E[ρ_0] ≥ E[mean density]`: a periodic pattern is itself dearer than mean field says. Part (c) bounds how much. In the example the extra cost per particle is at most `⟨(1+ψ)²⟩ ε ρ̄ ∫g / (4(1-ε))` for a density `ρ̄ (1+ψ)`. If `ρ̄ ∫g` is held fixed while `ρ̄` grows, `ε` and this cost go to zero like `1/ρ̄`.

## What it is for

It is a tool for `a-radial-pair-potential-has-a-crystal`. There a crystal has to be protected against additional density waves at a finite density of particles, and by (d) a mean-field calculation is enough for that. Positivity is really used: for `g` that is not positive definite, (a) and (d) fail in most small random examples.

## What was known

* The case `u` arbitrary with the weaker bound `Var ≤ ∫ ρ u²` follows from the spectral gap of Y. Kondratiev, T. Kuna and N. Ohlerich (arXiv:1103.5079, Section 4.3; for every activity), as stated in A. Göbel, M. Jenssen, M. Michelen, M. Pappik, W. Perkins and L. Schiller (arXiv:2606.28009, Theorem 1.12 and Lemma 2.5). The identity in step 1 of our proof is the one behind such gaps. The same paper (Corollary 1.3) shows that such a gas in `R^d` has no phase transition at any activity if `φ` decays exponentially, as in the example.
* **(a) is in essence known.** On finitely many sites, with the state-dependent activity `π_X` in place of the density `ρ`, it is Theorem 3.12 of Z. Chen and S. Wang, *High-Dimensional Ultra-Log-Concave Distributions* (arXiv:2609.23994, September 2026), a discrete Brascamp-Lieb inequality. Their matrix `K_n` is `1/π + g` for a gas with a pair potential, and their proof is the one in step 3. Their Corollary 3.15 is the bound for the covariance. What is added here is short: the bound is concave in `π`, so `π` may be replaced by its mean `ρ`; and the proof is written out for the continuum.
* The upper bound in (c) is known: it is the bound by the Kirkwood-Monroe functional (M. Jex, M. Lewin and P. S. Madsen, arXiv:2210.07785, Theorem 10). A lower bound of the kind in (c), with `φ` in place of `g` and a self-energy term, is in J.-M. Caillol (arXiv:cond-mat/0211113, Section III.B), for repulsive `φ` with positive Fourier transform.
* That the full free energy `F` is strictly convex in the density is known for every stable interaction (J.-M. Caillol, J. Phys. A, 2002, arXiv:cond-mat/0104390).
* (b) is no deeper than (a): it follows from (a) through the Legendre transform, and (d) and the lower bound in (c) follow from (b). That `F` minus the ideal gas is convex follows in the same way from the spectral gap of 2013; the term `(1/2) ∫∫ ρgρ` is what goes beyond it. We have not found (b) and (d) stated in earlier work so far; the search is not finished.

One AI agent wrote the proof. Another one read it line by line, found it correct, and supplied part (c) and step 4, which the first one checked. It has not been checked by computer; (a), (b) and (c) were tested on small systems summed exactly.
