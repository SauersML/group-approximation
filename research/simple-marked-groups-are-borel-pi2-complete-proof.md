---
rg: 2
id: simple-marked-groups-are-borel-pi2-complete-proof
kind: route
title: In the closure of the hyperbolic groups both the simple and the non-simple groups are dense, so Baire's theorem excludes an F_sigma description
target: simple-marked-groups-are-borel-pi2-complete
requires:
  - fp-simple-groups-are-isolated
---

Let `n >= 2`, and let `𝒮 ⊆ 𝒢_n` be the set of simple groups.

**Facts used.**
1. *(Minasyan--Osin--Witzel, arXiv:1911.01137v3.)* Let `𝒢 = ⋃ 𝒢_n` be the space of all finitely generated marked groups,
   where `𝒢_n` is a clopen subspace of `𝒢_(n+1)` by adding the generator 1. Let `ℋ_0 ⊆ 𝒢` be the set of marked groups that
   are hyperbolic, not virtually cyclic, and without nontrivial finite normal subgroups. Then simplicity is generic in the
   closure of `ℋ_0` (Proposition 1.3): the simple groups contain a dense `G_δ` subset of it. The closure of `ℋ_0` is perfect
   (stated after Proposition 1.3 there, from Osin's *A topological zero-one law and elementary equivalence of finitely
   generated groups*, Theorem 2.9).
2. Hyperbolic groups are finitely presented (Gromov). A finitely presented simple group is an isolated point
   (`fp-simple-groups-are-isolated`).
3. *(Wadge; see Kechris, Classical Descriptive Set Theory, Theorem 22.10.)* A subset of a zero-dimensional Polish space that
   is `Π^0_2` and not `Σ^0_2` is `Π^0_2`-complete.

**Proof.** `𝒮` is `G_δ`: `G` is simple iff it is nontrivial and, for all words `g, h`, either `h = 1` or `g` is a product of
conjugates of `h^(±1)`. For fixed words and a fixed product each of these conditions is clopen. (Nontriviality is an open
condition, the complement of one point.)

Let `𝒞` be the intersection of `𝒢_n` with the closure of `ℋ_0`. It is compact, and it is not empty, since it contains `F_2`
with a generating `n`-tuple. As `𝒢_n` is clopen in `𝒢`, `ℋ_0 ∩ 𝒢_n` is dense in `𝒞`, `𝒞` has no isolated points, and by fact
1 `𝒮 ∩ 𝒞` contains a dense `G_δ` subset of `𝒞`.

No group in `ℋ_0 ∩ 𝒢_n` is simple. Such a group is finitely presented. If it were simple, it would be isolated in `𝒢`, and so
in `𝒞`. But `𝒞` has no isolated points. So `𝒞 \ 𝒮` is dense in `𝒞`.

Suppose that `𝒮` is `F_σ`. Then `𝒞 \ 𝒮` is a dense `G_δ` subset of `𝒞`. By Baire's theorem it meets the dense `G_δ` set
contained in `𝒮 ∩ 𝒞`, a contradiction. So `𝒮` is `Π^0_2` and not `Σ^0_2`, and fact 3 gives the statement. ∎
