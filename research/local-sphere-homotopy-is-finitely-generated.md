---
rg: 2
id: local-sphere-homotopy-is-finitely-generated
kind: claim
title: Every homotopy group of the K(n)-local sphere is a finitely generated module over the p-adic integers (OpenAI)
---

**ESTABLISHED (literature import)** by `local-sphere-homotopy-is-finitely-generated-citation`. The result is OpenAI's, not ours.

**Theorem.** For every prime `p`, every height `n >= 1` and every integer `t`, the homotopy group in degree `t` of the `K(n)`-localization of the `p`-completed sphere is a
finitely generated module over the `p`-adic integers `Z_p`. The same holds for the `K(n)`-localization of every finite `p`-local spectrum.

**What it gives us.**

- Each of these groups is a finite group plus a free `Z_p`-module of finite rank. With the rational computation of Barthel, Schlank, Stapleton and Weinstein, for the sphere
  the rank in degree `t` is the number of subsets `I` of `{1, ..., n}` for which the sum of `1 - 2i` over `i` in `I` equals `t`.
- *A finiteness theorem for the cohomology of a compact `p`-adic Lie group.* The proof goes through the statement that the continuous cohomology
  `H^a(P_n; (E_n)_(2t)/p)` is finite for every `a >= 0` and every integer `t`. Here `E_n` is Morava E-theory and `P_n` the Morava stabilizer group (the ordinary one; the same
  follows for the extended one). For `t = 0` the coefficients are the Lubin--Tate ring modulo `p`. For `n >= 2` they are infinite.

**What it does not say.** The paper asserts no uniform bound on the number of generators or on the order of the torsion as `p`, `n` or `t` varies.

Source: OpenAI, *Finite generation for the K(n)-local sphere*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Finite-generation-for-the-Kn-local-sphere-September-24-2026
