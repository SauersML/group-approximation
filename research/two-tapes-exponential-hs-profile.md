---
rg: 2
id: two-tapes-exponential-hs-profile
kind: claim
title: "A visible three-cycle in Brin 2V forces exponentially large matrix dimension"
artifacts:
  - research/artifacts/two-tapes-branches/positive-dimension.md
---

For a fixed finite presentation of 2V and a fixed positive separation of the internal three-cycle from the identity, every unitary model with maximum normalized Hilbert–Schmidt relator defect δ>0 sufficiently small has log d ≥ c/δ² for c>0. Indeed at least exp(c′/δ²) internal adjoint Laplacian eigenvalues are at most Cδ². This is absolute rank, not relative rank.

**Terms.** They are those of the [note](artifacts/two-tapes-branches/positive-dimension.md) and of section 1 of [two-tapes-non-mf.md](artifacts/two-tapes-non-mf.md).

- `2V` acts on pairs of infinite binary sequences. The *internal* group `K` is the copy of `2V` on the half where the first sequence begins with 0. Internal prefixes are read after this 0 has been removed.
- `S` is a fixed finite list of involutions that generates `K`. It contains the exchange `h` of the internal prefixes 01 and 10 of the first sequence.
- The *internal three-cycle* `b` permutes the internal prefixes 01, 10, 11 of the first sequence cyclically. Its *separation* from the identity is a number `β > 0` with `‖b − I‖₂ ≥ β`, where `b` is evaluated by a fixed word and `‖·‖₂` is the normalized Hilbert–Schmidt norm.
- The *internal adjoint Laplacian* is `L = Σ_{s∈S} (C_s − I)*(C_s − I)` on the space of `d × d` matrices, which has dimension `d²`. Here `C_s` is conjugation by the matrix of `s`. Eigenvalues are counted with multiplicity.

**Constants.** `c`, `c′`, `C` and the bound below which `δ` must lie depend only on the presentation, the chosen words, `S` and `β`. They do not depend on `d` or on the model.
