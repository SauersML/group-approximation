---
rg: 2
id: adian-rabin-exponent-ten
kind: claim
title: "No Markov property, not even being trivial, is decidable for finitely presented groups with Dehn function at most K n^10"
distinct_from:
  no-markov-property-is-decidable-at-quadratic-dehn-function: that has the optimal exponent 2, but uses a preprint; this uses only published theorems.
  polynomial-dehn-fp-groups-have-nonuniform-word-problem: that is the uniform word problem at exponent 18; this has a smaller exponent and covers all Markov properties.
---

**ESTABLISHED (2026-12-16)** by `adian-rabin-exponent-ten-proof`, from the embedding theorem of Birget, Olshanskii, Rips and
Sapir in its effective form (`bors-embedding-is-effective-in-the-machine`).

For `d ≥ 10` let `𝒬_d` be the class of finitely presented groups with Dehn function at most `K n^d` for some `K`. No
algorithm decides, from finite presentations of groups in `𝒬_d`, whether the group is trivial, whether a given word is
trivial in it, or whether it has `P`, for any Markov property `P` of `𝒬_d` in the sense of
`killing-one-word-collapses-a-rel-hyperbolic-overgroup`.

Here every group in the construction lies in the class, and no search over sizes is needed.
