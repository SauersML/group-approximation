---
rg: 2
id: bfss-model-has-one-threshold-bound-state
kind: claim
title: "For every N >= 2 the SU(N) matrix quantum mechanics of Banks, Fischler, Shenker and Susskind has, after removal of the centre of mass, exactly one normalizable state of energy zero (OpenAI)"
---
**ESTABLISHED (literature import)** by `bfss-model-has-one-threshold-bound-state-via-openai`. The theorem is due to
OpenAI, [*The unique threshold bound state of the SU(N) BFSS model*](https://github.com/openai/math/tree/main/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026), 24 September 2026.

**In plain words.** A certain quantum system of nine matrices with fermionic partners is a candidate for a description of M-theory. For this to make sense the system must have, apart from the free motion of its centre of mass, exactly one bound state of energy zero for each size `N` of the matrices, although there are states of arbitrarily small positive energy too. This was predicted in the 1990s and is now proved.

**Statement.** Let `N >= 2` and let `f_ABC` be the structure constants of `su(N)` in an orthonormal basis of traceless Hermitian matrices. On the functions from `R^(9(N^2-1))` to an irreducible module of the Clifford algebra with generators `theta_(alpha A)`, `alpha <= 16`, consider the sixteen supercharges `Q_alpha` of the model (formula (1.1) of the paper). Let `H` be the nonnegative self-adjoint operator that belongs to the closure of the quadratic form
`(1/16) sum over alpha of ||Q_alpha u||^2` on the smooth functions with compact support that are invariant under `SU(N)`, which acts on the matrices and on the fermions together, in the Hilbert space of all invariant square-integrable functions. Then the kernel of `H` has dimension one. It consists of states that are invariant under `Spin(9)`.

**History, as told in the paper.** The prediction is due to Witten and became central in the proposal of Banks, Fischler, Shenker and Susskind. For `N = 2` Sethi and Stern computed the index, that is, the number of even minus the number of odd states, after Yi's work on it. Together with the invariance under rotations named below this gives uniqueness for `N = 2`; the paper refers to lectures of Lin for the difference between this and the general conjecture. Moore, Nekrasov and Shatashvili computed the main term for all `N`, and Green and Gutperle, and Konechny, argued for the index one under assumptions on the region far out. Sethi and Stern, and Hasler and
Hoppe, showed that states of energy zero are invariant under rotations. Porrati and Rozenberg, and Kac and Smilga, proposed to deform the model by a mass; what was missing was the control when the mass tends to zero. The proof here uses the deformation by a mass that Berenstein, Maldacena and Nastase had introduced.

**What it gives us.** No page here depends on it yet. For `N = 2` the same operator has infinitely many positive eigenvalues; see `su2-matrix-model-has-positive-eigenvalues`.

**Not said.** The state is not written down. The theorem is about this quantum system, not about whether it describes M-theory.
