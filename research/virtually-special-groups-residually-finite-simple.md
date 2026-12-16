---
rg: 2
id: virtually-special-groups-residually-finite-simple
kind: claim
title: "A non-elementary virtually special hyperbolic group without nontrivial finite normal subgroups is fully residually finite simple, with simple quotients that contain any given alternating group"
distinct_from:
  torsion-free-cubulated-residually-finite-simple: "that claim is for torsion-free groups only; here torsion is allowed"
---

**Theorem.** Let `G_1,...,G_k` be non-elementary virtually special hyperbolic groups with `E_{G_i}(G_i) = {1}`, that is, without nontrivial finite normal subgroups. Let `M_i ⊂ G_i` be finite sets and `n ∈ N`. Then there are a finite simple group `S` that contains a copy of `Alt(n)`, and epimorphisms `ρ_i: G_i -> S` such that `ρ_i` is injective on `M_i` for every `i`.

**What this answers.** P.-E. Caprace, arXiv:1709.05949, Problem 5.19(i), first question: "Is every non-elementary virtually special hyperbolic group `G` with `E_G(G) = {1}` fully residually finite simple?" The answer is yes. The conclusions of Corollaries 5.9–5.11 and 5.17 there, stated under the hypothesis that all hyperbolic groups are residually finite, hold for virtually special groups without this hypothesis. (For 5.9 and 5.10 divide by the largest finite normal subgroup first; it is allowed to be nontrivial there.) The second question of (i), "Fully
residually alternating?", is not answered.

**Remarks.** The hypothesis on finite normal subgroups is necessary: a finite normal subgroup `E ≠ 1` is mapped to a normal subgroup of `S`, so if `ρ` is injective on `E`, then `S = ρ(E)` has at most `|E|` elements, and such a `ρ` is not injective on a set with more than `|E|` elements. The proof is Caprace's argument for Corollary 5.11 with the unconditional quotient theorem; it does not use the classification of finite simple groups. For what was known before see `torsion-free-cubulated-residually-finite-simple`; with torsion: free products of residually finite groups other than the infinite dihedral group (Tamburini–Wilson) and many right-angled Coxeter groups (Buran, arXiv:1906.00857) even have the corresponding property with alternating quotients. We found no earlier answer to the question (search of 2026-12-16).
