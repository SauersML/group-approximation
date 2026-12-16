---
rg: 2
id: torelli-type-subgroups-have-fixed-price-one
kind: claim
title: The Torelli group and the Johnson kernel of a surface of genus >= 3, and all deeper Johnson terms for genus >= 5, have fixed price one, and so does every subgroup of the mapping class group containing one of them (at most one boundary component)
distinct_from:
  commuting-infinite-subgroup-families-fixed-price-one: that is the general statement about commuting families; this finds such families in normal subgroups of mapping class groups, and needs only Gaboriau's criterion.
  ia-type-subgroups-have-fixed-price-one: that is the analogue for automorphism groups of free groups.
---

Let `S` be a compact connected oriented surface of genus `g` with at most one boundary component, and `Mod(S)` its mapping class group (fixing the
boundary pointwise).

**Theorem.** Let `h ≥ 1` and `g ≥ 2h + 1`. Let `N` be a normal subgroup of `Mod(S)` containing a nontrivial mapping class supported on a subsurface
of genus `h` with one boundary component. Then every `Γ` with `N ≤ Γ ≤ Mod(S)` has fixed price one.

**Consequences.** Let `I(S)` be the Torelli group and `K(S)` the Johnson kernel.

1. **`g ≥ 3`.** Every subgroup of `Mod(S)` containing `K(S)` has fixed price one. This includes `K(S)`, `I(S)`, and the preimage in `Mod(S)` of any subgroup of
   `Sp_(2g)(Z)`.
2. **`g ≥ 5`.** Let `V` be a verbal subgroup with `V(F_2) ≠ 1`. Every subgroup of `Mod(S)` containing `V(K(S))` has fixed price one. This includes all terms of the lower
   central and derived series of `K(S)` and `I(S)`, and all terms of the Johnson filtration.

**The genus bound in 1 is sharp for closed surfaces.** For the closed surface of genus 2, `I(S) = K(S)` is free of infinite rank (Mess, Topology 31, 1992), so its cost
is infinite.

**With one boundary component item 1 is easy.** Then the twist about `∂S` is central of infinite order and lies in `K(S)`, so every group containing `K(S)` has an
infinite central subgroup, and hence fixed price one, in every genus `g ≥ 1` (Gaboriau). The content of the theorem is the closed case and, with boundary,
the normal subgroups that contain no nontrivial power of this twist.

**Not decided here.** The deeper terms for `g = 3, 4`, and for `g = 2` with one boundary component. (For the closed surface of genus 2 they are nonabelian free groups, so
they do not have fixed price one.) Some condition on supports is needed: for closed `S`, `Mod(S)` has nontrivial normal subgroups that are free with
all nontrivial elements pseudo-Anosov (Dahmani--Guirardel--Osin, arXiv:1111.7048, Theorem 8.8). Their rank is at least 2, because a pseudo-Anosov element does not
generate a normal subgroup, so they do not have fixed price one.

**Credit and novelty.** For `Mod(S)` itself the result is known: Kida, arXiv:math/0512230, Appendix D, Propositions D.6 and D.7, by the same
kind of chain; Kar and Nikolov, arXiv:1210.2873, Theorem 3 (closed `S`, `g ≥ 2`); and Gaboriau's lecture notes on cost, version of 3 October 2025, Corollary 2.44
(`g ≥ 3`). The last two were found in a check by a second AI agent, which read these passages. The criterion
used is Gaboriau's (Invent. Math. 139, 2000, VI.24(3)). Graphs of commuting subgroups in these groups are, from memory and not checked, also used for other purposes
in work on the Johnson filtration. A criterion that passes from a subgroup up to a group does not give the statement for a normal subgroup, so the commuting elements
have to be found inside `N`. A short web search on 2026-12-15 did not find these statements for `I(S)` or `K(S)`. No priority is claimed.

Route: `torelli-type-subgroups-have-fixed-price-one-proof`.
