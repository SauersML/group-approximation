---
rg: 2
id: gigli-characterization-of-alexandrov-spaces-via-openai
kind: route
title: "OpenAI: Gigli's distributional curvature characterization of Alexandrov spaces"
target: gigli-characterization-of-alexandrov-spaces
requires: []
---

**By citation.** OpenAI, [*Gigli’s distributional curvature characterization of Alexandrov spaces*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Giglis-distributional-curvature-characterization-of-Alexandrov-spaces-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 (in part): "Let `n ≥ 2` be an integer, let `κ ∈ R`, and let `(M, d)` be a complete separable metric space. The following conditions are equivalent. (A) `(M, d)` is an `n`-dimensional Alexandrov space with curvature bounded below by `κ`. (B) With `m = H^n_d`, the space `(M, d, m)` has full support, is `RCD((n − 1)κ, n)`, and satisfies" the inequality in the statement.

**Lean.** OpenAI's [scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/356.md) on this topic lists only the companion paper *Weak Hessian bounds along every geodesic in RCD spaces* and names a Lean proof of its theorem (`WeakHessian.lean`), which is one ingredient here. It names none of the theorem above. We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
