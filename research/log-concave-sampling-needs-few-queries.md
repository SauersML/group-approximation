---
rg: 2
id: log-concave-sampling-needs-few-queries
kind: claim
title: "Sampling from a well-conditioned log-concave density on R^d with known mode, up to 1/10 in total variation, takes at most C_e d^e first-order queries for every e > 0, and at least c log d for large d (OpenAI)"
---

**ESTABLISHED (literature import)** by `log-concave-sampling-needs-few-queries-citation`. The result is OpenAI's, not ours.

Let `V` be a twice continuously differentiable function on `R^d`, `d >= 2`, with `V(0) = 0`, gradient 0 at the origin and all eigenvalues of its Hessian between 1 and 2 at every point. The target is the probability measure with density proportional to `exp(-V)`. An algorithm learns about `V` only by asking for the exact pair of `V(x)` and the gradient of `V` at points `x`
of its choice; it may use random numbers, and the computation between questions is not limited. Let `Q(d)` be the least number of questions with which an algorithm, in every run, produces for each such `V` a point whose law differs from the target by at most 1/10 in total variation.

**Theorem.** For every `e > 0` there is a constant `C_e` with `Q(d) <= C_e d^e` for all `d >= 2`. There are absolute constants `c > 0` and `d_0` with `Q(d) >= c log d` for all `d >= d_0`.

**What it does not say.** It counts questions, not computing time. The minimizer of `V` is known in advance, and the accuracy is fixed. Between `c log d` and `C_e d^e` the true growth is open here.

Source: OpenAI, *Subpolynomial query complexity for well-conditioned log-concave sampling*, 26 September 2026, https://github.com/openai/math/tree/main/preprints/Subpolynomial-query-complexity-for-well-conditioned-log-concave-sampling-September-26-2026
