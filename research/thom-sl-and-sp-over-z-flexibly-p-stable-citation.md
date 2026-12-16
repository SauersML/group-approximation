---
rg: 2
id: thom-sl-and-sp-over-z-flexibly-p-stable-citation
kind: route
title: Import Theorem A of Thom's preprint arXiv:2612.24298v1
target: thom-sl-and-sp-over-z-flexibly-p-stable
requires: []
---
Citation import, at statement level. The PDF of arXiv:2612.24298v1 was read in full on 2026-12-15. AI agents then read the proof in parts and
found no gap; what was read, and what was not, is in `notes/ga-open/thom-2612-24298-proof-check.md`.
The paper is not refereed, so this route is as reliable as an unrefereed preprint.

Verbatim, p. 1: "Theorem A. (i) The group SL(d, Z) is flexibly P-stable for d ≥ 6. (ii) The group Sp(2g, Z) is flexibly P-stable for g ≥ 5."

Verbatim, p. 1: "We call Y_n ⊇ X_n a flexible enlargement if |Y_n|/|X_n| → 1. We extend permutations by the identity on the added points. The group G
is flexibly P-stable if every asymptotic action admits a flexible enlargement and homomorphisms τ_n : G → Sym(Y_n) such that
d_{Y_n}(σ_n(g), τ_n(g)) → 0 (g ∈ G)."

Verbatim, p. 11: "In ongoing joint work, the author and several collaborators have extended Theorem A to arithmetic subgroups of connected absolutely
almost simple groups of relative rank at least three over number fields. In particular, the bounds for SL and Sp become d ≥ 4 and g ≥ 3,
respectively."

Outline of the proof there: reduce to expanding sofic approximations (Stuck--Zimmer, Kun); lift each root subgroup by finite groups of almost
automorphisms (Kun--Thom, Alekseev--Thom), using that it is central in a Kazhdan subgroup; get the Steinberg relations uniformly in the parameters;
use bounded elementary generation and centrality of the Steinberg kernel; finish with Becker--Chapman's theorem on uniform approximate actions of
finite groups.
