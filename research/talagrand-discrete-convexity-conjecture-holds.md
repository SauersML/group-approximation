---
rg: 2
id: talagrand-discrete-convexity-conjecture-holds
kind: claim
title: If a family of sets is very likely, then the sets not covered by a bounded number of its members are small in Talagrand's sense (OpenAI)
---

**ESTABLISHED (literature import)** by `talagrand-discrete-convexity-conjecture-holds-citation`. The result is OpenAI's, not ours.

Let `0 < p < 1`, and let `mu_p` be the law of the random subset of `{1, ..., N}` that contains every element independently with probability `p`. A family `A` of subsets is
*`p`-small* if there is a family `G` such that every member of `A` contains some member of `G` and the sum of `p^|I|` over `I` in `G` is at most 1/2. Then `mu_p(A) <= 1/2`
by the union bound.

**Theorem.** Put `k = 2^75`. For every `N >= 1`, every `p` and every family `D` of subsets with `mu_p(D) >= 1 - 1/k`, the family of all sets that are not contained in a union of
`k` members of `D` is `p`-small. Members may be repeated, and nothing else is assumed about `D`.

**What it gives us.**

- If `D` has measure at least `1 - 1/k`, then every set outside one `p`-small family is contained in a union of `k` members of `D`. The number `k` depends neither on `N`
  nor on `p` nor on `D`.
- The paper derives from it the theorem of Park and Pham on positive selector processes: the event that such a process is much larger than its mean is `p`-small.
- No page of ours uses it so far.

**What it does not say.** The number `2^75` is not claimed to be best possible. The theorem is about unions of sets; Talagrand's question on convexity in Gaussian space, which served as the
model, is a different problem; the paper credits its solution to Hua, Song and Tudose.

Source: OpenAI, *Talagrand's discrete-convexity conjecture*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Talagrands-discrete-convexity-conjecture-September-23-2026
