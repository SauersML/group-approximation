---
rg: 2
id: explicit-double-over-f2-is-nonsofic-in-lean-proof
kind: route
title: The Lean proof of nonsoficity of one explicit double
target: explicit-double-over-f2-is-nonsofic-in-lean
requires: []
artifacts:
  - GroupApproximation/SurjunctiveNonsofic/Endpoint.lean
  - GroupApproximation/SurjunctiveNonsofic/EndpointOfNormalization.lean
  - GroupApproximation/SurjunctiveNonsofic/LaurentPair.lean
  - GroupApproximation/SurjunctiveNonsofic/LaurentPairResiduallyFinite.lean
  - GroupApproximation/SurjunctiveNonsofic/LaurentPairKazhdan.lean
  - GroupApproximation/SurjunctiveNonsofic/LaurentPairInfranormal.lean
  - GroupApproximation/KunThom/CompressorNormalizationCore.lean
---

The statement is `symmetricDouble_fg_surjunctive_not_isSofic` in `Endpoint.lean`. The groups `Ambient` and `Peripheral` are defined in `LaurentPair.lean`; they are `G` and `Gamma`. `IsSofic` is defined in `GroupApproximation/Sofic/Sofic.lean`. Residual finiteness of `G` is `ambient_residuallyFinite`.

**Steps of the Lean proof.**
1. `G` and `Gamma` have property (T), and `Gamma` is infranormal in `G` and not normal.
2. Theorem 4.1 of Kun and Thom: along a sofic approximation of `G`, permutations that asymptotically commute with `Gamma` still do so after conjugation by an element of `G` (`hasSequentialCentralizerNormalization_of_kazhdan_infranormal`).
3. If the double were sofic, so would be its extension by the swap of the two copies, `G *_Gamma (Gamma x C_2)`. There the swap commutes with `Gamma`. By step 2 so do its conjugates by elements of `G`, asymptotically. But one element of `G` moves an element of `Gamma` out of `Gamma`, and this gives a contradiction.
4. `G` is finitely generated, so the double is. `G` is residually finite, hence surjunctive, and the double of a surjunctive group is surjunctive (`isSurjunctive_symmetricDouble`).

**Verification.** The runs listed in `Palomar/SurjunctiveNonsoficSubmission.txt`, among them https://github.com/SauersML/group-approximation/actions/runs/34792730705, check two existence statements whose proofs use this theorem, at commit `232c77f169`. The axiom check follows all dependencies, so it covers this theorem.
