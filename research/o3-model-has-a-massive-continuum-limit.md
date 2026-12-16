---
rg: 2
id: o3-model-has-a-massive-continuum-limit
kind: claim
title: "The nearest-neighbour O(3) model on the square lattice has a continuum limit that is not Gaussian and has a mass gap (OpenAI)"
---

**ESTABLISHED (literature import)** by `o3-model-has-a-massive-continuum-limit-citation`. The result is OpenAI's, not ours.

On the square lattice let `q_x` be unit vectors in `R^3` with density proportional to `exp(b sum q_x . q_y)`, the sum over all pairs of neighbours, with respect to the uniform measure on the spheres. Let `mu_b` be the limit of this law on square tori of growing size; it exists for all large `b`. Let `C(x)` be the mean of the product of the first coordinates of `q_0` and `q_x`, and put

    chi = sum of C(x),        xi^2 = (1/(4 chi)) sum of |x|^2 C(x),        F_b(f) = (1/(xi sqrt(chi))) sum of f(x/xi) . q_x

for smooth test functions `f` with compact support and values in `R^3`; all sums are over the whole lattice.

**Theorem.** As `b` tends to infinity through all real values, `xi` tends to infinity, and the variables `F_b(f)` converge jointly in law and with all moments to a random field on the plane. This field is invariant under all rigid motions of the plane and under `O(3)` and is reflection positive. By reconstruction it gives a local, unitary relativistic quantum theory in dimension 1 + 1 with exactly one
vacuum, a nonzero orthogonal complement of the vacuum, and energy at least some `m > 0` on this whole complement. A connected four-point function is not zero, so that the field is not Gaussian.

**A particle.** [*An Isolated Particle Pole for the Two-Dimensional O(3) Spin Field*](https://github.com/openai/math/tree/main/preprints/An-Isolated-Particle-Pole-for-the-Two-Dimensional-O3-Spin-Field-October-4-2026), 4 October 2026: for the same field, up to the two units of length and field strength, the measure of squared masses in the two-point function is a positive point mass at some `m_1^2 > 0` plus a measure on `[(m_1 + d)^2, infinity)` for some `d > 0`.

**What it does not say.** It is about the model in two dimensions with this interaction and no external field. That the limit is the theory predicted by integrability is not claimed.

Source: OpenAI, *The canonical massive continuum limit of the two-dimensional O(3) model*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026
