---
rg: 2
id: artin-complexes-of-4335-and-5335-are-contractible
kind: claim
title: The Artin complexes of the compact hyperbolic Coxeter 4-simplex paths [4,3,3,5] and [5,3,3,5] are contractible
distinct_from:
  artin-complexes-of-5333-and-533-11-are-contractible: that is the other two compact hyperbolic 4-simplex tree diagrams, where Haettel's criterion fails; this is the two paths whose end labels are at least 4.
---

**ESTABLISHED (2026-12-16)** by `artin-complexes-4335-and-5335-via-k-pi-1`. It follows from the K(π,1) theorem of OpenAI, [*Harmonic heights and the Artin K(π,1) conjecture*](https://github.com/openai/math/tree/main/preprints/Harmonic-heights-and-the-Artin-K-pi-1-conjecture-September-23-2026), 23 September 2026, through `artin-complex-contractible-when-coxeter-group-infinite`. A direct proof is not known here. What follows was written before we knew this.

For `Λ = [4,3,3,5]` and `Λ = [5,3,3,5]` (paths `s_1 ⋯ s_5` with these consecutive labels), the
Artin complex `Δ_Λ` is contractible.

By `artin-k-pi-1-from-contractible-artin-complex`, `A_Λ` then satisfies the K(π,1) conjecture,
since every `Λ − {s}` is spherical.

Reduced to one statement about the `H_4` spherical Deligne complex,
`h4-deligne-complex-upward-flag-toward-5-edge`, through the route
`artin-complexes-4335-5335-contractible-via-haettel-criterion`.
