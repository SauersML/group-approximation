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

Count of 16 December 2026, by following all complete routes of the graph. It is a snapshot and will age. A table of what three methods reach is in `notes/branching-pairs/what-each-method-reaches.md`. In the morning 79 claims were established only through this theorem. Now 35 are. The other 44 have a second proof, most of them through `branching-kazhdan-pairs-have-equal-commutants`, a statement about pairs of Kazhdan subgroups that is proved with finite matrices and an averaging argument.

**The short list.** Four claims use the internal form of the commutant itself. Everything else on the list would follow from `kazhdan-compression-pairs-normalize-all-tracial-models`.

- `actor-commutant-has-liftable-masa-in-every-model` and `kazhdan-heat-maps-round-to-finite-algebras` say more or less that the commutant comes from finite algebras.
- `commutants-normalized-without-ambient-gap` and its example `fourteen-equations-force-an-unknown`. The pair there has two variables. The new method does not reach it: see the attempt in `kun-thom-commutant-is-that-of-the-laurent-group`.

**General statements on compression pairs.** (8) They speak about every pair of some kind, so no example can replace them. The new method proves them for pairs that contain a branching pair, for example for the pairs of Kun and Thom.
`kazhdan-compression-pairs-normalize-all-tracial-models`, `kt-centralizer-normalization-hs`, `hyperlinear-groups-kill-rigid-compression-defects`, `hyperlinear-infranormal-pair-centralizer-is-normal`, `infranormal-kazhdan-doubles-are-not-hyperlinear`, `kt-sofic-models-normalize-vn-commutants`, `crossed-product-of-r-by-rf-group-not-embeddable` (item 1 only; items 2 and 3 are independent), `group-ring-elementary-groups-nonhyperlinear`.

**Single groups in which no branching pair is known.** (3) `c-linear-sofic-nonhyperlinear-group` and `linear-soficity-depends-on-the-characteristic` need a group that is also linear sofic over a given field; `fournier-facio-has-no-purely-singular-free-near-representation` is about one given group.

**The unit group of the binary Leavitt algebra, and rings with a full defect.** (20) Not continued here. In the units of the tensor square the same statements hold without this theorem (`leavitt-square-units-have-no-unitary-or-rank-models`), and for the last claim of the list most cases follow from `2V` (`big-groups-no-hyperlinear-maps-from-2v`).
`binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear`, `binary-leavitt-nonembeddable-character`, `binary-leavitt-tracial-ultraproduct-images-are-trivial`, `binary-leavitt-unit-group-is-not-hyperlinear`, `binary-leavitt-units-not-char-zero-linear-sofic`, `binary-leavitt-units-over-any-field-are-not-hyperlinear`, `boundary-char-two-simple-kazhdan-is-not-hyperlinear`, `cohn-rank-four-has-full-hyperlinear-radical`, `full-defect-el-groups-not-char-zero-linear-sofic`, `full-defect-rings-have-full-hyperlinear-radical`, `hs-expander-block-decomposition`, `leavitt-24k-feasibility-has-a-uniform-gap`, `leavitt-central-sign-seed-for-lcs`, `leavitt-hs-block-compatibility`, `leavitt-steinberg-hs-stable`, `leavitt-unit-has-no-factorial-canonical-model`, `leavitt-unit-hyperlinear-gives-factorial-canonical-model`, `locally-stable-kazhdan-groups-exist-without-sofic`, `tracial-median-concentration`, `big-groups-have-no-maps-to-hyperlinear-groups`.

**Which property is missing where, and what supplies it.** Four explicit sources of groups without matrix models are now independent of this theorem: Brin's `2V` (`brin-2v-is-fp-simple-with-trivial-tracial-models`, in Lean), the lamp group (`lamp-rooms-group-has-no-matrix-imitation`), the Kun--Thom wreath products and doubles, and doubles over branching pairs (`doubles-over-branching-kazhdan-pairs-nonhyperlinear`).

- *Bare existence* (nonhyperlinear groups, undecidability, games, graphs, twisted factors): `2V` is enough. The lamp group gives existence with the shortest proof.
- *Finitely presented:* `2V`, a finitely presented group built from the lamp group in the paper on it, and for branching pairs a finitely presented cover of the configuration by the theorem of Shalom.
- *Property (T):* `2V` has it (`brin-2v-is-a-locally-stable-kazhdan-group`).
- *Torsion-free, dimension at most three:* `2V` and the lamp group have torsion. The Rips construction of Ollivier and Wise over a finitely presented branching pair supplies it (`fp-torsion-free-nonhyperlinear-via-branching-pairs`).
- *MF, surjunctive, weakly sofic, linear sofic over some field, built from residually finite pieces:* `2V` and the lamp group are not MF, and the other properties are not known here for either. The Kun--Thom wreath products and doubles have what most of these claims need, and they no longer depend on this theorem.
- *A central extension* is not what is missing in any claim on the list.
