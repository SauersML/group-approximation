---
rg: 2
id: a-t-menable-groups-have-no-one-way-machine
kind: claim
title: In a group with the Haagerup property, for instance an amenable group or Thompson's group V, every calming machine belongs to a finite subgroup, so it is reversible and detects nothing
distinct_from:
  a-t-menable-groups-have-no-rigid-compression-defect: that assumes that the subgroup has property (T) and concludes that it is finite; this assumes only the inequality of a calming machine, and finiteness comes out.
artifacts:
  - notes/new-branches/laws-of-finiteness.md
---

Calming machines are defined in `calming-machines-reverse-in-finite-dimension`, where it is also shown that `gAg^(-1) ≤ A` for `A = ⟨S⟩`. A machine is *one-way* if `gAg^(-1) ≠ A`.

**Theorem.** Let `(S, g)` be a calming machine in a countable group `G`.

1. There is a constant `C` such that in every unitary representation of `G`, for every vector `v`, every `s ∈ S` and every `k ≥ 0`

       |g^k s g^(-k) v - v| ≤ C E_S(v).

2. Let `A = ⟨S⟩`. If `G` has the Haagerup property, then `(S, g)` is a calming machine only if `A` is finite and `gAg^(-1) = A`; in any group these two conditions are also sufficient. In particular `gC_G(A)g^(-1) = C_G(A)`.

**Meaning.** The laws of `calming-machines-reverse-in-finite-dimension` need an element `x` that commutes with `A` such that `gxg^(-1)` does not. By part 2 there is none in a group with the Haagerup property. Thompson's group `V` has it (Farley), so this detector says nothing about `V`. By `cheap-copies-give-a-calming-machine` it follows that in such a group every copying table with `√|S| · ℓ · k < √N` belongs to a finite group `A`: an infinite group of moves cannot be copied cheaply there.
