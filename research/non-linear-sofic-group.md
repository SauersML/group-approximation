---
rg: 2
id: non-linear-sofic-group
kind: claim
title: Exhibit a group that is not linear sofic over some field
root: true
distinct_from:
  non-hyperlinear-group: that denies normalized Hilbert--Schmidt approximation; this denies normalized-rank approximation over one field, and neither property is known to imply the other.
  linear-sofic-nonsofic-group: that asks for a linear sofic group outside the sofic class; this asks for a group outside the linear sofic class over some field.
---

**SETTLED, GIVEN arXiv:2611.04599 (positive characteristic). A second proof, for `F = C`, is conditional on Elek's step and one of two theorems on unitary models (2026-12-15).** None of these is refereed by a journal, as far as we know. There are a countable group `G` and a field `F` such that `G` is not `F`-linear sofic.

**`F` of positive characteristic.** For every prime `p` some torsion-free hyperbolic group is not linear sofic over any field of characteristic `p`: Mghirbi--Douglas, arXiv:2611.04599, Corollary 7.13(c). For `p = 2` OpenAI's example is enough, as they say there. One group works for all `p`:
`group-not-linear-sofic-in-any-positive-characteristic-exists`. This alone settles the root: `non-linear-sofic-group-via-positive-characteristic`.

**`F = C`.** *Elek's step* turns rank models over `C` of certain groups into unitary models. It is from the manuscript *A group which is not linearly sofic* (author line "GPT-6.3 Astra, with minor help of Gabor Elek", 14 December 2026). A proof is written out at `char-two-elementary-rank-models-give-unitary-models`. All witnesses
over `C` use it. Each also needs a group that has no faithful, or no nontrivial, unitary matrix models:

| Witness over `C` | Route | Why the group it needs has no such models |
|---|---|---|
| `EL_80(F_(2^20)[D])`, `D` a Kun--Thom double (the group of the manuscript) | `non-linear-sofic-group-via-elek` | commutants of Kazhdan groups are internal: Liu; Alekseev--Liu--Thom, arXiv:2609.37761 (`kazhdan-commutants-are-internal`), with Thom, arXiv:2609.27795 |
| the unit group of the binary Leavitt algebra `L`, finitely presented and simple | `non-linear-sofic-group-via-binary-leavitt` | the internality theorem, by an argument of this repository, checked by AI agents only, that does not use Thom's preprint (`leavitt-nonhyperlinear-from-internal-commutants`, then `binary-leavitt-units-not-char-zero-via-nonhyperlinear`) |
| `EL_m(F_(2^20)[2V])`, `2V` Brin's group, `m` large | `non-linear-sofic-group-via-brin-2v` | all tracial models of `2V` are trivial (`brin-2v-is-fp-simple-with-trivial-tracial-models`), proved in Lean without assumptions |
| the unit group of `L (x) L`, finitely presented and simple | `non-linear-sofic-group-via-leavitt-square` | it is simple and contains `2V`; the internality theorem gives it as well |

So over `C` the statement stands if Elek's step is right and one of the two theorems on unitary models is right (the internality theorem, with the deduction in the second row, or the theorem on `2V`); the last witness then works in either case. Elek's step is not in Lean. If it fails, no witness over `C` remains, and the case of positive characteristic is not affected. That the two unit groups are finitely presented, and that the second is simple, is taken from claims that import a further preprint, Khanh, arXiv:2609.08428. Neither is needed for the root.

The text below and the comparison lines above were written while this was open.

The field matters.  Arzhantseva--Paunescu prove that `C`-linear soficity
equals `Q`-linear soficity (Theorem 6.5) and passes to finite fields of
varying characteristic (Theorem 8.2, Observation 8.4).  Their Question 8.6
asks whether it passes to one fixed finite field.  A group that is not linear
sofic over `F_2` need not fail over `C`.  Over a fixed computable field,
[[linear-soficity-recognition-has-a-pi2-upper-bound]] ties this root to a
single two-generator test group.

A non-weakly-sofic group would close this root for every field at once, by
[[linear-sofic-implies-weakly-sofic-over-every-field]].

## Attempts

- **Kaplansky over characteristic two.** (Done in 2026 with other groups: arXiv:2611.04599, see the top. The case of the Leavitt unit group is open.) By
  [[linear-sofic-group-algebra-is-stably-finite]], a one-sided inverse pair
  in `F_2[G]` makes `G` non-linear-sofic over every field of characteristic
  two.  The Leavitt unit group is the candidate, through
  [[leavitt-unit-group-algebra-not-directly-finite]], which is open.
- **Kaplansky for the Kun--Thom wreath.** Dead: its group algebras are stably
  finite over every field ([[kun-thom-wreath-stably-finite]]), so the rank
  obstruction there must be genuinely metric.
- **Transcribing the nonsoficity proof: dead in every rank row (2026-09-12, lane
  `weakly-sofic-extension`).**
  - Both permutation-specific steps of Kun--Thom 4.1 fail in normalized rank
    over every field:
    - rounding from property (T) ([[kazhdan-rank-rounding-fails-over-every-field]]);
    - one-piece transport (`research/artifacts/rank-row-compression-audit-2026-09-12.md`,
      Section 3).
  - (Dead since 2026-12-15: `c-linear-sofic-groups-kill-rigid-compression-defects` is refuted, so this way to the root is closed.) The criterion itself was a win--win. Over `C` it is
    [[c-linear-sofic-groups-kill-rigid-compression-defects]], and if it holds it gives
    this root with `F = C` through [[non-linear-sofic-via-c-rank-row-defect]].
  - Non-weak-soficity cannot be reached this way at all: the Kun--Thom wreath is weakly
    sofic and carries a rigid defect ([[weakly-sofic-groups-can-carry-rigid-defects]]).
  - See `research/artifacts/weakly-sofic-extension-metric-scope-2026-09-12.md`.
- **The Bowen--Chapman double, transcribed (2026-09-12, lane `nls-rank-metric-witness`).**
  - **The consumer transfers.** Suppose the peripheral subgroup normalizes rank
    almost-centralizers over `F`. Then the Lean double
    `SymmetricDouble Ambient Peripheral` is not `F`-linear sofic.
  - **The step-by-step proof of that normalization is dead in characteristic two**
    ([[non-linear-sofic-via-bowen-chapman-rank-transcription]]). Congruence
    representations of the ambient group itself defeat both rounding steps
    ([[bowen-chapman-ambient-rank-models-do-not-round-peripheral]]).
  - **Still open:**
    - the normalization itself, over any field;
    - expander pieces of sublinear dimension;
    - step (K) in odd or zero characteristic.
  - **The double decides a strict link.** It is weakly sofic
    ([[residually-finite-doubles-are-weakly-sofic]]) and nonsofic, so it decides a
    strict link of the chain, as the wreath does.
  - See `research/artifacts/nls-rank-metric-witness-2026-09-12.md`.
