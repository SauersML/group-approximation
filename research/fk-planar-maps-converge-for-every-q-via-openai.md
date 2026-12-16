---
rg: 2
id: fk-planar-maps-converge-for-every-q-via-openai
kind: route
title: "OpenAI: scaling limits of spherical Fortuin-Kasteleyn planar maps below, at and above q = 4"
target: fk-planar-maps-converge-for-every-q
requires: []
---

**By citation.** OpenAI, [*Canonical conformal limits of subcritical FK planar maps*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Canonical-conformal-limits-of-subcritical-FK-planar-maps-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 of the first paper, in part: "There is a deterministic sequence `a_n = a_n(q) > 0` with `a_n → 0` such that, through all positive integers, `((φ_n)_* m_n, K_n(a_n), Γ_n) ⟹ (μ_h, {(z, w, D_h(z, w)) : z, w ∈ Ĉ}, Γ)`." Theorem 1.1 of the paper on `q > 4`: "For every fixed real `q > 4`, there is a deterministic constant `c(q) ∈ (0, ∞)` such that, as `n → ∞` through all positive integers, `(V(M_n), c(q) n^{−1/2} d_n, μ_n) ⟹ (T_e, d_e, μ_e)` in the Gromov–Hausdorff–Prokhorov topology".

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem for `q > 4` ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/211.md), statement file `FKCRT.lean`), and none for `q <= 4`. We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of the four theorems, with their definitions, in the papers themselves. The other three papers are linked on the page of the claim. The proofs were not read here.
