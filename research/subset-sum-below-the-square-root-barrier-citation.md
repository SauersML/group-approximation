---
rg: 2
id: subset-sum-below-the-square-root-barrier-citation
kind: route
title: "Citation of OpenAI, Subset Sum in Time O(2^{0.49n}), the main theorem"
target: subset-sum-below-the-square-root-barrier
requires: []
---

**By citation.** OpenAI, [*Subset Sum in Time O(2^{0.49n})*](https://github.com/openai/math/tree/main/preprints/Subset-Sum-in-Time-2-power-0-49n-October-4-2026), 4 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subset-Sum-in-Time-2-power-0-49n-October-4-2026/subset-sum.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The repository lists no Lean proof for it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The time `2^(n/2)` is due to E. Horowitz and S. Sahni (1974); R. Schroeppel and A. Shamir (1981) needed only memory `2^(n/4)` for it. X. Chen, Y. Jin, T. Randolph and R. Servedio (2023) had a gain by a power of `n`. N. Howgrave-Graham and A. Joux (2010) and others had smaller exponents for random inputs.
