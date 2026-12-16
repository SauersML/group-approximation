---
rg: 2
id: every-smooth-quintic-has-a-gepner-stability
kind: claim
title: Every smooth complex quintic threefold has a numerical Bridgeland stability condition for which the twist by O(1) followed by the spherical twist at O raises all phases by 2/5 (OpenAI)
---

**ESTABLISHED (literature import)** by `every-smooth-quintic-has-a-gepner-stability-citation`. The result is OpenAI's, not ours.

Let `X` be a smooth quintic hypersurface in the complex projective space `P^4`, and let `D` be its bounded derived category of coherent sheaves. Let `T` be the spherical twist at the structure sheaf `O_X`, so that `T(E)` is the cone of
`RHom(O_X, E) (x) O_X -> E`, and put `Phi(E) = T(E (x) O_X(1))`. Let `K` be the Grothendieck group of `X` modulo the radical of the Euler pairing.

**Theorem.** There is a numerical Bridgeland stability condition `(Z, P)` on `D`, with the support property on `K (x) R`, such that for all `E` in `D` and all real `phi`

- `Z(Phi(E)) = exp(2 pi i/5) Z(E)`,
- `Phi` maps the category `P(phi)` of semistable objects of phase `phi` onto `P(phi + 2/5)`,
- `Z(O_x) = -1` for every closed point `x` of `X`.

This is Toda's Conjecture 3.1 of 2013 for the quintic (arXiv:1305.0345).

**What it does not say.** It is a theorem of existence for smooth quintic threefolds; that the stability condition is unique is not part of the statement.

Source: OpenAI, *A Gepner stability condition on every smooth quintic threefold*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/A-Gepner-stability-condition-on-every-smooth-quintic-threefold-September-24-2026
