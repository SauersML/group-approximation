---
rg: 2
id: kazhdan-commutants-are-internal
kind: claim
title: "Every finitely generated Kazhdan group has internal commutants in tracial matrix ultraproducts"
distinct_from:
  at-op62-holds-for-representation-lifts: "That proves the genuine-coordinate special case; this quantifies over arbitrary approximate lifts."
  kt-centralizer-normalization-hs: "That is invariance under ambient conjugation; this describes the coordinate algebra of the commutant."
  actor-commutant-has-liftable-masa-in-every-model: "That is a weaker partition-object claim at a particular pair with vertex-rounding assumptions; this is full internality for every Kazhdan homomorphism."
artifacts:
  - research/artifacts/liu-analytic-leaves-proof-acceptance-2026-09-20.md
  - research/artifacts/liu-theorem-five-assembly-cross-review-2026-09-20.md
  - research/artifacts/liu-section-six-acceptance-and-thom-bypass-2026-09-20.md
  - research/artifacts/liu-block-construction-audit-2026-09-20.md
  - research/artifacts/liu-internality-normalization-audit-2026-09-20.md
  - research/artifacts/liu-cairn-integration-2026-09-20.md
---

## Attribution

Jihao Liu, [*Nonhyperlinear groups exist*](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf) (2026-09-20), Theorem 1.2 / 6.7. This node records or conditionally uses Liu's result; it does not claim that analytic contribution for Cairn.

**ESTABLISHED by the checked written chain for Jihao Liu's Theorem 1.2 / 6.7.** The graph now derives this claim from separately accepted analytic leaves and reviewed assembly, not a blanket citation of the final theorem. This is mathematical written-proof acceptance with named background imports, not a Lean certificate or an external human referee verdict.

For every finitely generated discrete group H with property (T), every nonprincipal ultrafilter omega on N, every sequence d_n>=1 and every homomorphism pi:H->U(M), where M=prod_omega(M_(d_n),tr_(d_n)), there are unital *-subalgebras A_n<=M_(d_n) with
```
pi(H)' cap M = [A_n]_omega.
```
The dimensions and ultrafilter are the specified originals. Pi need not be injective or preserve the regular character. The conclusion does NOT assert that supplied generator lifts are genuine representations or that their uncorrected exact coordinate centralizers suffice.

## Connections

This shared analytic premise feeds compression normalization and sequential Kazhdan heat rounding. It does not by itself assert dimension-free rounding of arbitrary bistochastic channels. The integration guide traces the two downstream group routes and their distinct scopes.

## Attempts

2026-09-20, initial pass: bounded parallel audits inspected §§3–8 and the Leavitt interface, leaving the long analytic imports open. That historical review boundary is superseded here by full written reconstructions of Theorem 3.2, Theorem 4.3, Lemmas 5.2–5.4, and the Section 6 matching/exhaustion implications, plus an independent cross-review of Theorem 5.1 assembly. Proposition 3.1 already had a checked direct proof. The route `kazhdan-internality-from-blocks-and-exhaustion` therefore has a closed derivation. Houdayer–Vaes, Ioana and standard property-(T)/finite-tracial-algebra facts remain explicitly credited background inputs. This does not certify every theorem in Liu's paper; in particular his stronger subgroup-only, one-model normalization statement has a separate review boundary.

2026-12-15: four fresh AI readers, started by `ga-audit`, read arXiv:2609.37761v2 as a whole and Liu's Sections 3 to 6 in three parts. They found no gap. What was read, by whom, and what was not is in
`research/artifacts/internal-commutants-reading-2026-12-15.md`. Liu's manuscript and that paper are two versions of one approach, so they do not confirm each other independently.

## What would fall with this theorem

Count of 16 December 2026, by following all complete routes of the graph: 75 claims are established only through this theorem. The list gives them with the reason why nothing else carries them now. It is a snapshot and will age.

- **General statements about models of Kazhdan pairs.** (14) They are forms of the theorem or apply to every group of some kind, so one group such as `2V` cannot replace it.
  `kazhdan-compression-pairs-normalize-all-tracial-models`, `kazhdan-heat-maps-round-to-finite-algebras`, `kt-centralizer-normalization-hs`, `hyperlinear-groups-kill-rigid-compression-defects`, `hyperlinear-infranormal-pair-centralizer-is-normal`, `infranormal-kazhdan-doubles-are-not-hyperlinear`, `hs-uniform-compression-stability-at-the-theorem-e-pair`, `actor-commutant-has-liftable-masa-in-every-model`, `kt-sofic-models-normalize-vn-commutants`, `kun-thom-wreath-factor-is-exact-nonnormalized-commutant`, `branching-kazhdan-pairs-are-not-hyperlinear`, `self-similar-kazhdan-full-groups-not-hyperlinear`, `properly-infinite-rings-have-nonhyperlinear-units`, `wreath-amalgam-over-the-cube-is-not-hyperlinear`.
- **Statements about the wreath products and doubles of Kun and Thom.** (10) The only proof in this graph that these groups are not hyperlinear goes through this theorem. That they are not sofic needs only `kun-thom-nonsofic-wreath`.
  `kun-thom-wreath-family-is-not-hyperlinear`, `kun-thom-lamp-wreath-is-not-hyperlinear`, `kt-q2-double-is-not-hyperlinear`, `kt-doubles-are-mf-but-not-hyperlinear`, `kt-double-reduced-cstar-is-not-mf`, `kt-intermediate-wreaths-missing-normal-core-not-hl`, `kt-mf-models-have-a-universal-trace-blind-word`, `kt-wreath-relative-canonical-actor-exactification`, `kun-thom-wreath-hyperlinear-radical-is-fibre-parity`, `el80-over-double-ring-is-not-char-zero-linear-sofic`.
- **Existence statements whose group must also be weakly sofic or linear sofic over some field.** (5) Neither is known for `2V`.
  `weakly-sofic-not-hyperlinear`, `weakly-sofic-not-c-linear-sofic`, `c-linear-sofic-nonhyperlinear-group`, `group-ring-elementary-groups-nonhyperlinear`, `linear-soficity-depends-on-the-characteristic`.
- **Existence statements whose group must also be MF or surjunctive.** (16) `2V` is not MF, and it is not known here to be surjunctive.
  `fp-surjunctive-nonhyperlinear-group-exists`, `fp-surjunctive-mf-nonhyperlinear-group`, `nonhyperlinear-surjunctive-stably-finite-witnesses`, `sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions`, `total-collapse-all-cover-homology`, `total-collapse-bounded-cover-homology`, `total-collapse-countable-union`, `total-collapse-homological-boundary`, `total-collapse-inverse-problems`, `total-collapse-shift-fibre`, `total-collapse-shuffler-nearby-cantor-quotients`, `total-collapse-simple-host-obstruction`, `total-collapse-sparse-radical`, `total-collapse-transfer-boundaries`, `total-collapse-transport-package`, `total-collapse-two-particle`.
- **Failures of permanence, and exact groups.** (6) The group must be built from residually finite or amenable pieces, or be exact. For soficity separate statements stand: `sofic-semidirect-product-closure-fails`, `fg-solvable-kernel-split-extension-can-be-nonsofic`, `normal-rf-subgroups-product-can-be-nonsofic`, `unrestricted-wreath-of-sofic-groups-nonsofic-part`, `nonsofic-hyperbolic-group`.
  `exact-groups-need-not-be-hyperlinear`, `hyperlinear-rf-gluing-permanence-fails`, `fg-solvable-kernel-split-extension-nonhyperlinear`, `normal-rf-subgroups-product-can-be-nonhyperlinear`, `unrestricted-wreath-of-sofic-groups-can-be-nonsofic`, `crossed-product-of-r-by-rf-group-not-embeddable`.
- **Torsion-free groups.** (4) `2V` has torsion. For soficity see `fp-torsion-free-nonsofic-group-of-cd-at-most-three`. The part on 13 relators stands without this theorem: `thirteen-relator-universal-group-is-not-hyperlinear`.
  `fp-torsion-free-nonhyperlinear-bcc-group-exists`, `fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three`, `nonhyperlinear-groups-with-few-relators`, `fournier-facio-has-no-purely-singular-free-near-representation`.
- **The unit group of the binary Leavitt algebra, and rings with a full defect.** (19) `2V` is not known to embed in these groups. It embeds in the units of the tensor square, and there the same statements hold without this theorem: `leavitt-square-units-have-no-unitary-or-rank-models`. For stability see `brin-2v-is-a-locally-stable-kazhdan-group`.
  `binary-leavitt-unit-group-is-not-hyperlinear`, `binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear`, `binary-leavitt-nonembeddable-character`, `binary-leavitt-tracial-ultraproduct-images-are-trivial`, `binary-leavitt-units-not-char-zero-linear-sofic`, `binary-leavitt-units-over-any-field-are-not-hyperlinear`, `boundary-char-two-simple-kazhdan-is-not-hyperlinear`, `cohn-rank-four-has-full-hyperlinear-radical`, `full-defect-el-groups-not-char-zero-linear-sofic`, `full-defect-rings-have-full-hyperlinear-radical`, `hs-expander-block-decomposition`, `leavitt-24k-feasibility-has-a-uniform-gap`, `leavitt-central-sign-seed-for-lcs`, `leavitt-hs-block-compatibility`, `leavitt-steinberg-hs-stable`, `leavitt-unit-has-no-factorial-canonical-model`, `leavitt-unit-hyperlinear-gives-factorial-canonical-model`, `locally-stable-kazhdan-groups-exist-without-sofic`, `tracial-median-concentration`.
- **Very large groups.** (1) For most of the groups listed there a proof from `2V` exists: `big-groups-no-hyperlinear-maps-from-2v`.
  `big-groups-have-no-maps-to-hyperlinear-groups`.

These have a second support since December 2026, mostly from Brin's group `2V` (`brin-2v-is-fp-simple-with-trivial-tracial-models`, proved in Lean without assumptions, `GroupApproximation/TwoTapes/Solution.lean`; the deductions from it are not in Lean, and those on linear soficity also need `char-two-elementary-rank-models-give-unitary-models`): `non-hyperlinear-group`, `hyperlinear-recognition-undecidable`, `non-linear-sofic-group`,
`some-group-is-linear-sofic-over-no-field`, `non-ce-twisted-group-factor-exists`, `binary-lcs-perfect-qc-strict-qa-gap-exists`, `perfect-completeness-constant-soundness-lcs-compiler`, `qc-isomorphic-not-qa-isomorphic-graph-pair-exists`, `non-ce-quantum-automorphism-group-of-finite-graph-exists`,
`explicit-group-standard-form-correlation-outside-qa`, `large-brin-groups-have-only-trivial-matrix-models`, `higher-brin-groups-via-branching-pairs`.
