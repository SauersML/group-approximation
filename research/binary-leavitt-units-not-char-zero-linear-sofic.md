---
rg: 2
id: binary-leavitt-units-not-char-zero-linear-sofic
kind: claim
title: The binary Leavitt unit group over F_2 is not linear sofic over any field of characteristic zero
distinct_from:
  binary-leavitt-unit-group-is-f2-linear-sofic: that open claim is about rank models over F_2; this excludes rank models over fields of characteristic zero.
  binary-leavitt-unit-group-is-not-hyperlinear: that excludes normalized Hilbert--Schmidt models of the same group; this excludes normalized rank models in characteristic zero.
  non-linear-sofic-group: that asks for some group and some field; this names a finitely presented infinite simple group with property (T).
---

Let `H = L_(F_2)(1,2)^x`. Then `H` is not linear sofic over `C`, nor over any other field of characteristic zero.

`H` is finitely presented, infinite, simple and has property (T) (`binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear`). It is not
sofic (`openai-leavitt-unit-nonsofic`) and not hyperlinear (`binary-leavitt-unit-group-is-not-hyperlinear`).

**What it rests on.** Besides the step named under Attribution, whose proof is written out in this graph, the proof uses that commutants of Kazhdan groups are
internal (Liu, manuscript of September 2026; Alekseev--Liu--Thom, arXiv:2609.37761). These are 2026 preprints, not refereed as far as we know.
The node is `kazhdan-commutants-are-internal`; if it fails, this is open again. The route `binary-leavitt-units-not-char-zero-lin-sofic-proof` also uses Thom, arXiv:2609.27795; the route
`binary-leavitt-units-not-char-zero-via-nonhyperlinear` does not. We found no earlier statement about the Leavitt unit group (searched 2026-12-15).

**What stays open for `H`.** Rank models over finite fields: in each fixed characteristic `p` (for `p = 2` see
`binary-leavitt-unit-group-is-f2-linear-sofic`), and in characteristic tending to infinity. If all of these are excluded,
`H` is not weakly sofic (`fp-simple-weak-soficity-is-finite-field-linear-soficity`).

**Attribution.** The key step is due to the manuscript *A group which is not linearly sofic* (GPT-6.3 Astra with Gabor Elek); see
`char-two-elementary-rank-models-give-unitary-models`.
