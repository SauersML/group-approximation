---
rg: 2
id: o4-lattice-mass-gap-has-exact-asymptotics
kind: claim
title: "The mass gap of the nearest-neighbour O(4) model on the square lattice is asymptotic to 32 e^(pi/4 - 1/2) sqrt(b) e^(-pi b) as the inverse temperature b tends to infinity (OpenAI)"
distinct_from:
  o3-model-has-a-massive-continuum-limit: "That page is about the existence of a continuum limit for spins in R^3. This one gives the leading term of the mass gap for spins in R^4, on the lattice."
---

**ESTABLISHED (literature import)** by `o4-lattice-mass-gap-has-exact-asymptotics-citation`. The result is OpenAI's, not ours.

On the square lattice let `s_x` be unit vectors in `R^4` with density proportional to `exp(b sum s_x . s_y)`, the sum over all pairs of neighbours, with respect to the uniform measure on the spheres, and let `mu_b` be the limit of this law on square tori of growing even size. Call one of the two directions time. By reflection positivity `mu_b` defines a Hilbert space, built from all bounded functions of finitely many spins at times
`>= 0`, and the shift by one step of time gives a positive operator `T_b` of norm at most 1 on it that fixes the vector `w` of the constant function. Let

    m(b)  =  - log || T_b on the orthogonal complement of w ||.

**Theorem.** `m(b) e^(pi b) / sqrt(b)` tends to `32 e^(pi/4 - 1/2)` as `b` tends to infinity.

**What it does not say.** It is a statement about the lattice model. No rate for the convergence is given on this page.

Source: OpenAI, *Exact mass asymptotics for the two-dimensional O(4) lattice model*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Exact-mass-asymptotics-for-the-two-dimensional-O4-lattice-model-October-5-2026
