---
rg: 2
id: scalar-expanding-kazhdan-blocks-give-internality
kind: claim
title: "Matching approximate scalar-expanding Kazhdan blocks recovers the full commutant"
distinct_from:
  at-op62-holds-for-representation-lifts: "That assumes genuine representations in every coordinate; here the blocks are approximate and are supplied only with scalar gaps."
artifacts:
  - research/artifacts/liu-section-six-acceptance-and-thom-bypass-2026-09-20.md
  - research/artifacts/liu-internality-normalization-audit-2026-09-20.md
---

## Attribution

Jihao Liu, [*Nonhyperlinear groups exist*](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf) (2026-09-20), Lemma 6.4 and Proposition 6.5. This node records or conditionally uses Liu's result; it does not claim that analytic contribution for Cairn.

Fix a homomorphism pi of a finitely generated Kazhdan group into a specified tracial matrix ultraproduct. Suppose its generator lifts admit reducing block decompositions after a vanishing total squared HS perturbation, with discarded trace tending to zero and one FIXED positive scalar gap on every nonzero retained block. Then pi(H)' cap M is internal in those matrix dimensions.

Here the squared Hilbert-Schmidt perturbation is measured in the normalized 2-norm of M_(d_n) and summed over the generators. A list v_1..v_k of unitaries on a block of rank r has scalar gap c if
(1/(4k)) sum_j ||[v_j,x]||_2^2 >= c ||x||_2^2 for all x in M_r of trace zero. The generating list may contain repetitions; the assembly uses each generator twice.

The coordinate blocks need only satisfy group relations asymptotically; unequal ranks are allowed. The conclusion captures off-diagonal multiplicity intertwiners, not merely diagonal scalar matrices. Liu Proposition 6.5 uses Lemma 6.4 to bound initially unbounded HS witnesses, obtain asymptotically equal ranks for matching blocks, align each cluster with a least-rank representative, and generate coherent matrix units W_i W_j^*.

## Attempts

2026-09-20, initial pass: the partial audit left this claim open. The full written proof in `scalar-expanding-kazhdan-blocks-internality-proof` now establishes the exact conditional assertion, with Jihao Liu's authorship retained. Its stated hypotheses are not inferred by this route: the graph supplies their existence separately. This is written-proof acceptance, not new Lean verification.
