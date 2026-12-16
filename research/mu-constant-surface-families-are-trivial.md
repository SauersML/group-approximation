---
rg: 2
id: mu-constant-surface-families-are-trivial
kind: claim
title: Every holomorphic one-parameter family of isolated hypersurface singularities in complex three-space with constant Milnor number is locally topologically trivial (OpenAI)
---

**ESTABLISHED (literature import)** by `mu-constant-surface-families-are-trivial-citation`. The result is OpenAI's, not ours.

Let `F(x, t)` be a holomorphic function of `x` near the origin of `C^3` and of `t` in a disc `D` around 0, and write `f_t(x) = F(x, t)`.

**Theorem.** Suppose that for every `t` in `D` the function `f_t` vanishes at the origin and has an isolated critical point there, and that its Milnor number at the origin does not depend on `t`. Then, after shrinking `D` and the
neighbourhoods, there are homeomorphism germs `phi_t` of `C^3` at the origin with `phi_t(0) = 0`, `phi_0 = id` and `f_t(phi_t(x)) = f_0(x)`, and `phi_t(x)` and the inverse maps are jointly continuous in `x` and `t`.

**What it gives us.**

- The homeomorphisms preserve the functions, so they carry the zero set of `f_0` to that of `f_t` and also match the nearby levels.
- *Multiplicity.* By a theorem of Fernández de Bobadilla and Pełka, in every dimension, the multiplicity is constant in such a family. So a family with constant Milnor number in `C^3` keeps both the embedded topology and the
  multiplicity. In `C^4` the page `zariski-multiplicity-conjecture-is-false` has two germs with the same embedded topology and different multiplicities, and so they do not lie in one such family.

**What it does not say.** The theorem is about families. It does not say that two germs in `C^3` with the same Milnor number, or with the same embedded topology, lie in one family. Whitney's conditions need not hold along such a family (examples of Briançon and Speder).

Source: OpenAI, *Topological triviality of mu-constant families of surface singularities*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Topological-triviality-of-mu-constant-families-of-surface-singularities-September-24-2026
