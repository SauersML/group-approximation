---
rg: 2
id: closed-mapping-class-groups-satisfy-relative-pbh
kind: claim
title: Every closed-surface mapping class group Mod(S_g), g ≥ 3 (and every torsion-free finite-index subgroup of Mod(S_2)), sharply embeds in a type [A_2] actor modulo its kernel (relative PBH, FFWZ Conjecture 1.8, at closed MCG)
distinct_from:
  closed-mcg-embeds-in-rational-projective-full-group: that is the R1 route to full Boone–Higman for closed MCG; this is the weaker relative form, which Boone–Higman implies.
  relative-permutational-boone-higman-conjecture: that is the conjecture for all decidable inputs; this is its closed-MCG instance.
---

**ESTABLISHED (2026-12-16)** by `closed-mapping-class-groups-satisfy-relative-pbh-via-bh`, from OpenAI's proof of the
Boone--Higman conjecture
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026),
`boone-higman-conjecture`). The text below was written while this was open. Explicit or smaller hosts are still of
interest.

Posed by lane bh-invent-02, 2026-09-19.

It is implied by Boone–Higman for `Mod(S_g)` (FFWZ Theorem C,
`boone-higman-implies-relative-permutational-bh`), and hence by R1.

Route `closed-mcg-relative-pbh-via-dehn-thurston-lattice-port` gets it from one finiteness
gate. That gate uses a translation port adjoined on the lattice `ML_Z`, not one taken from
the group: by `mapping-class-ports-are-dehn-thurston-translations-not-twists`, no abelian
subgroup of `Mod(S_g)` can be a port.
