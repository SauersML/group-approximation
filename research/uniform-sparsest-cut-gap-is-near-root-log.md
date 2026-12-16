---
rg: 2
id: uniform-sparsest-cut-gap-is-near-root-log
kind: claim
title: "For uniform sparsest cut the Goemans-Linial relaxation can be off by a factor of nearly sqrt(log n) (OpenAI)"
---
**ESTABLISHED (literature import)** by `uniform-sparsest-cut-gap-is-near-root-log-via-openai`. The theorem is due to
OpenAI, [*Near-square-root logarithmic integrality gaps for uniform sparsest cut*](https://github.com/openai/math/tree/main/preprints/Near-square-root-logarithmic-integrality-gaps-for-uniform-sparsest-cut-September-24-2026), 24 September 2026.

That it is NP-hard to approximate the minimum within any constant factor is another theorem of OpenAI, on the page [[uniform-sparsest-cut-np-hard-within-constants]].

**In plain words.** One wants to cut a network into two parts so that few links are cut, compared with the number of pairs that are separated. The best known fast methods solve an easier geometric problem instead. How far can the two answers be apart? Almost as far as the known upper bound allows.

**Statement.** Let `c_ij >= 0` be capacities on the pairs of `n` points. `OPT` is the minimum, over all sets `B` of points that are not empty and not everything, of the capacity between `B` and its complement divided by `|B| (n - |B|)`. `GL` is the minimum of the sum of `c_ij d(i, j)` over all `d(i, j) = |x_i - x_j|^2`, with points `x_i` in a Hilbert space, that satisfy the triangle
inequality and have sum one over all pairs. Always `GL <= OPT`. There are a constant `a > 0` and capacities on `n` points, for a sequence of `n` that tends to infinity, with `GL > 0` and `OPT/GL >= a sqrt(log n)/(log log n)^3`.

**History, as told in the paper.** Arora, Rao and Vazirani proved `OPT <= C sqrt(log n) GL`. Devanur, Khot, Saket and Vishnoi had a gap of order `log log n`, and Kane and Meka one of `exp(a sqrt(log log n))`. For general demands, where some pairs count more than others, Khot and Vishnoi showed that the gap is not bounded, and Naor and Young had the order `sqrt(log n)`, which is sharp by a theorem of Chang, Naor and Ren. The paper says that these lower bounds do not imply such a bound when all pairs count the same.

**What it gives us.** No page here depends on it yet.

**Not said.** The bound is not claimed for every `n`, and it is a statement on this relaxation, not on all algorithms.
