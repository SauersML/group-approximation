---
rg: 2
id: symmetric-sign-matrix-singularity-rate-one-half
kind: claim
title: "A random symmetric n x n matrix with entries 1 and -1 is singular with probability (1/2 + o(1))^n (OpenAI)"
---

**ESTABLISHED (literature import)** by `symmetric-sign-matrix-singularity-rate-one-half-citation`. The result is OpenAI's, not ours.

**Theorem.** Let `A_n` be a symmetric `n x n` matrix whose entries on and above the diagonal are independent and uniform on `{1,-1}`. Then

    P(det A_n = 0)  =  (1/2 + o(1))^n       as n -> infinity.

Two equal rows alone already reach this rate, as the paper remarks: two given rows agree with probability exactly `2^(-n)`, by `n - 2` independent comparisons away from the two diagonal places and two more for these places.

**With a bias.** If the entries on and above the diagonal are independent and equal to 1 with a fixed probability `p` different from 0, 1/2 and 1, the rate is `p^2 + (1-p)^2` in place of `1/2`, as OpenAI's list says: [*The sharp singularity rate for biased symmetric sign matrices*](https://github.com/openai/math/tree/main/preprints/The-sharp-singularity-rate-for-biased-symmetric-sign-matrices-October-4-2026), 4 October 2026.

**What it does not say.** The error term is not made explicit.

Source: OpenAI, *The sharp exponential rate of singularity for symmetric Bernoulli matrices*, 3 October 2026, https://github.com/openai/math/tree/main/preprints/The-sharp-exponential-rate-of-singularity-for-symmetric-Bernoulli-matrices-October-3-2026
