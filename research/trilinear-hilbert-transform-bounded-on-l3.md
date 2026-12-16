---
rg: 2
id: trilinear-hilbert-transform-bounded-on-l3
kind: claim
title: "The trilinear Hilbert transform with slopes 1, 2, 3 is bounded from L^3 x L^3 x L^3 to L^1 (OpenAI)"
---

**ESTABLISHED (literature import)** by `trilinear-hilbert-transform-bounded-on-l3-citation`. The result is OpenAI's, not ours.

For Schwartz functions `f_1, f_2, f_3` on the real line let `T(f_1,f_2,f_3)(x)` be the principal value of the integral of `f_1(x-t) f_2(x-2t) f_3(x-3t) dt/t`.

**Theorem.** There is a constant `C` with `||T(f_1,f_2,f_3)||_1 <= C ||f_1||_3 ||f_2||_3 ||f_3||_3` for all Schwartz functions. So `T` extends to a bounded trilinear map from `L^3 x L^3 x L^3` to `L^1`.

**What it does not say.** Other exponents and other slopes are not treated. The full conjecture asks for a larger range of exponents.

Source: OpenAI, *An L3 bound for the trilinear Hilbert transform*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/An-L3-bound-for-the-trilinear-Hilbert-transform-October-5-2026
