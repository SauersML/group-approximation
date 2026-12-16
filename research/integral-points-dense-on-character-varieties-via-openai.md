---
rg: 2
id: integral-points-dense-on-character-varieties-via-openai
kind: route
title: "OpenAI: potential density of integral points on SL_r character varieties of curves"
target: integral-points-dense-on-character-varieties
requires: []
---
**By citation.** OpenAI, [*Integral points on character varieties of curves*](https://github.com/openai/math/tree/main/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026), 25 September 2026, Theorem 1.1.

> There is a finite extension L/K such that M_r(X)(O_L) intersected with Y(C) is Zariski dense in Y, and hence in every irreducible
> component of Y. [...] It also holds for the entire character variety without boundary conditions; in that case one may take K = Q.

Here `K` is a number field containing the eigenvalues of the prescribed classes and `Y` the locus they define. The theorem also names a
field `L` explicitly.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/027.md)): only a compatibility statement used in the construction. Existence and density of integral points are not in it. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
