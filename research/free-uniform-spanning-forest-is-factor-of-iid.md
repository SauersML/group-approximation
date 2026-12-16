---
rg: 2
id: free-uniform-spanning-forest-is-factor-of-iid
kind: claim
title: "The free uniform spanning forest of every infinite graph, and every invariant determinantal measure on a countable group, is a factor of independent random labels (OpenAI)"
---
**ESTABLISHED (literature import)** by `free-uniform-spanning-forest-is-factor-of-iid-via-oa`. The theorem is due to
OpenAI, [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/tree/main/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026), 25 September 2026.

**In plain words.** Give every place of an infinite network its own random number, independently of all others. Then each edge can
decide by a fixed rule, from the numbers around it, whether it belongs to the forest, and the result is exactly the free uniform
spanning forest. The rule is the same for all networks and needs no starting point.

**Statement.**
1. There is one Borel rule, invariant under isomorphisms and without a root, that turns independent uniform labels on the
   vertices of any infinite connected locally finite simple graph into a random set of edges with the law of its free uniform
   spanning forest. So the forest is a factor of IID under every unimodular random graph of this kind.
2. Let `G` be a countable group. Every probability measure on subsets of `G` that is strongly Rayleigh and invariant under
   translation is a factor of independent uniform labels on `G`.
3. In particular this holds for the determinantal measure of every self-adjoint `K` on `l^2(G)` with `0 <= K <= 1` that commutes
   with translations.

**What it gives us.** No amenability and no finite models are used, so this works for the groups that are not sofic. Invariant
random forests with `2 + 2b` edges at each place on average, where `b` is the first L2-Betti number, are used in
`product-sets-grow-by-the-first-l2-betti-number` and `spectral-gap-from-the-first-l2-betti-number`; by part 1 they can be
taken as factors of independent labels. `ordered-determinantal-laws-couple-invariantly` gives something that this does not:
couplings that keep one set inside the other.

**Not said.** The rule may have to look arbitrarily far. It is not claimed that the measures are isomorphic to Bernoulli shifts.
