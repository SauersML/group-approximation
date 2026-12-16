---
rg: 2
id: nonhyperlinear-hyperbolic-group
kind: claim
title: A word-hyperbolic group is not hyperlinear
root: true
distinct_from:
  nonsofic-hyperbolic-group: That only excludes permutation approximation; this excludes unitary Hilbert--Schmidt approximation and implies that target.
  non-hyperlinear-group: That general existence target is established using Liu; this imposes word hyperbolicity, which the known witnesses do not acquire.
  kazhdan-hyperbolic-hs-stability-kills-hyperlinearity: That is a conditional construction theorem; this asks for an actual witness satisfying its input or another construction.
artifacts:
  - research/artifacts/liu-new-frontiers-2026-09-20.md
---

OPEN. Exhibit a word-hyperbolic group with no faithful tracial
matrix-ultraproduct model. This would also give a nonsofic and
non-residually-finite hyperbolic group. It does not follow from the
nonhyperlinear quotient of a hyperbolic Rips cover.

## Attempts

2026-09-20: applying Jihao Liu's internality theorem to the existing
compression witnesses does not solve the transport problem. The
repository theorem `hyperbolic-local-embedding-kills-compression-certificates`
rules out both embedding these witnesses and realizing them as marked
limits of subgroups of hyperbolic groups. This is stronger than an
unproved transfer lemma: the unchanged certificate cannot survive.
The torsion-free double of cohomological dimension at most three is
not proved hyperbolic.

A separate surviving route is flexible HS stability of a Kazhdan
hyperbolic group with positive second Betti number, through the existing
Dogon--Vigdorovich finite-central-extension argument. The concrete
`ghb7-flexibly-hs-stable` candidate is still open: its relevant positive
second Betti number belongs to the torsion-free congruence kernel, not
GHB7 itself. Known Kazhdan property does not by itself give this stability.
Start with its recorded
degree-two obstruction, not another attempt to embed a Leavitt group.

2026-12-15: literature check and an attempt to combine the two results of autumn
2026, the non-hyperlinear groups (Thom, arXiv:2609.27795; Alekseev--Liu--Thom,
arXiv:2609.37761) and the nonsofic hyperbolic groups (OpenAI; Sandhu--Thom,
arXiv:2610.24836). A search on this date found no paper that answers the
question. Douglas--Mghirbi, *Non-soficity of OpenAI's torsion-free hyperbolic
group*, version 1.2.1, Section 7, list it as open for OpenAI's group.

- **The compression obstruction does not combine with hyperbolicity by exact
  relations.** By `hyperbolic-factors-kill-compression-witnesses`, no
  non-hyperlinear double `G *_H G` of Alekseev--Liu--Thom embeds in the unitary
  matrices over `L(Gamma)`, for `Gamma` hyperbolic. This goes beyond
  `hyperbolic-local-embedding-kills-compression-certificates`, which is about group
  elements. The reason is a general theorem,
  `solid-algebras-normalize-kazhdan-commutants`. Branching pairs fail in the same way.
- **The rank obstruction has no unitary version.** It needs a finite field,
  matrices with bounded denominators, and errors of small rank
  (Douglas--Mghirbi, Section 5).
- **What the nonsofic hyperbolic groups lack is stability.** By
  `nonhyperlinear-hyperbolic-iff-stable-quotientless`, this claim holds iff some
  hyperbolic group that is not residually finite is flexibly HS-stable. No second
  Betti number is needed.
- **Still open.** An injective homomorphism of such a double into the unitary group of
  an ultraproduct of algebras `M_k(L(Gamma_n))`, or of one `M_k(L(Gamma_1 x Gamma_2))`,
  with hyperbolic groups, would prove this claim. Neither is excluded. The next
  step is to decide whether commutants of Kazhdan groups are internal in
  ultraproducts of the algebras `M_k(L(Gamma_n))`.
