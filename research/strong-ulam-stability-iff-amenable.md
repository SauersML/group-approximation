---
rg: 2
id: strong-ulam-stability-iff-amenable
kind: claim
title: A countable group is amenable exactly when all its uniform almost representations on Hilbert spaces can be repaired (OpenAI)
distinct_from:
  lamplighter-closure-invariants-cannot-decide-f-amenability: that is a barrier for invariants which every lamplighter group has; strong Ulam stability is not one of them, and here it is shown to be the same as amenability.
---

**ESTABLISHED (literature import)** by `strong-ulam-stability-iff-amenable-citation`. The result is OpenAI's, not ours.

For a map `mu: G -> U(H)` with `mu(1) = 1` let its defect be the supremum over all `g, h` of `||mu(gh) - mu(g)mu(h)||`, in operator norm.
A countable group `G` is **strongly Ulam stable** if for every `eps > 0` there is `delta > 0` such that on every Hilbert space `H`, of
finite or infinite dimension, every map of defect at most `delta` is within `eps`, uniformly on `G`, of a unitary representation on `H`.

**Theorem.** `G` is strongly Ulam stable if and only if `G` is amenable.

Kazhdan (1982) proved that amenable groups are stable. New is the converse: for every countable group `G` that is not amenable and every
`delta > 0` there are a separable `H` and a map of defect less than `delta` whose uniform distance from every unitary representation on
`H` is more than `1/10`.

**What it gives us.**

- A new test for amenability: it is enough to repair, or to fail to repair, uniform almost representations.
- For the search for groups without finite models: repair on all Hilbert spaces, uniformly over the group, is never available for a
  group that is not amenable, hence not for any nonsofic group. An argument "almost representations can be repaired, so there are too
  few of them" has to restrict the dimension (finite), the norm (for example Hilbert--Schmidt), or the uniformity.
- `thompson-f-is-not-amenable` and this theorem together: `F` is not strongly Ulam stable.

**What it does not say.** Nothing about finite-dimensional Hilbert spaces alone. That weaker property, called Ulam stability, does hold for some groups
that are not amenable, by Glebsky, Lubotzky, Monod and Rangarajan for many higher-rank lattices, as the introduction recalls.

Source: OpenAI, *Strong Ulam Stability Characterizes Amenability*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Strong-Ulam-Stability-Characterizes-Amenability-October-5-2026
