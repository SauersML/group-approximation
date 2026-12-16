---
rg: 2
id: one-group-shows-all-profinite-abelian-groups
kind: claim
title: One finitely presented group shows every second countable profinite abelian group in its asymptotic cones
---

An asymptotic cone of a group is what one sees of it from infinitely far away. It depends on a
sequence of scales `d` and on an ultrafilter `ω`.

For a metric space `𝒞` call a closed separable set `E ⊂ 𝒞` a *wall* if `𝒞 ∖ E` is not connected, while
`𝒞 ∖ E'` is connected for every closed proper subset `E'` of `E`. Let `𝓗(𝒞)` be the group of all homeomorphisms of `𝒞`
that map every wall onto itself, with the topology of pointwise convergence. Both notions depend only
on the topology of `𝒞`.

**Theorem.** There is a finitely presented group `Γ` with the following property. For every second countable
profinite abelian group `K` there is a sequence of scales `d_K` such that for every non-principal
ultrafilter `ω` the topological groups `𝓗(Con(Γ, d_K))` and `K` are isomorphic, and every wall of this cone is
homeomorphic to `K`.

So `Con(Γ, d_K)` and `Con(Γ, d_L)` are homeomorphic only if `K` and `L` are isomorphic, even if the two cones are
taken with different ultrafilters.

**Corollary.** The smallest number of points that one has to remove from a cone of `Γ` to disconnect it takes
every value `1, 2, 3, ...`, and also the value infinity.

**In other words.** By Pontryagin duality the groups `K` are the duals of the countable torsion abelian
groups. So each countable torsion abelian group has its own cone of `Γ`, and different groups have
different cones. For example, the trivial group belongs to a cone with cut points, the finite groups belong to
cones with finite walls, and the `p`-adic integers belong to a cone whose walls are Cantor sets.

**What was known.** The proof of `finitely-presented-group-with-continuum-many-cones` shows this for the groups
`∏_{p ∈ S} Z/p` with an infinite set `S` of primes, without the topology on `𝓗`. That page names the earlier work,
above all by Osin and Ould Houcine (arXiv 1108.2100, Theorem 1.1), who have a finitely presented group for which the number in
the corollary takes the value 1 and all primes as values. Cornulier and Tessera (arXiv 1203.4696, Theorem 6.21) describe the cones of an
infinite sum of groups `Z/p`, for one fixed prime `p`, with invariant ultrametrics.

**What we do not know.** Can a circle be a wall in a cone of a finitely presented group? In our group `Γ` the
central part of a cone never contains a circle, whatever the scales are, because high powers of a central
element become short (last remark of the proof).

## Status

Proved in `one-group-shows-all-profinite-abelian-groups-proof`. One AI agent, the one that
had read the page before this one, read the proof once and found no error. A second AI agent read the
final text once, with the corollary and the last section, and found no gap. No human expert has checked it. The
proof relies on the theorem of Olshanskii that is used there; its statement was compared with the original paper. Three short web searches found no earlier
result of this kind.
