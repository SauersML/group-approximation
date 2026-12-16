---
rg: 2
id: finitely-presented-group-with-continuum-many-cones
kind: claim
title: Some finitely presented group has continuum many pairwise non-homeomorphic asymptotic cones
---

An asymptotic cone of a group is what one sees of it from infinitely far away. It depends on a
sequence of scales `d` and on an ultrafilter `ω`.

**Theorem.** There is a finitely presented group `Γ` and, for every infinite set `S` of prime
numbers, a sequence of scales `d_S`, such that for every non-principal ultrafilter `ω` the cones
`Con(Γ, d_S)` are pairwise non-homeomorphic. So `Γ` has at least continuum many asymptotic
cones up to homeomorphism. The continuum hypothesis is not used.

A stronger form is in `one-group-shows-all-profinite-abelian-groups`: one finitely presented group has a
different cone for every second countable profinite abelian group.

**The question.** In Sapir's survey *Some group theory problems*: "Is there a finitely
presented group with continuum asymptotic cones (assuming CH)?" The survey says that it can
probably be attributed to Gromov. The answer is yes. If CH holds, no finitely generated group has
more than continuum many cones (Kramer, Shelah, Tent and Thomas, arXiv math/0306420), so then the
number is exactly the continuum.

**What was known.** Drutu and Sapir (arXiv math/0405030) have a finitely generated group with
continuum many cones; it is not finitely presented. Kramer, Shelah, Tent and Thomas have
finitely presented groups with `2^(2^ℵ_0)` cones if CH fails, and with one cone if CH holds. Olshanskii and
Sapir (arXiv math/0504350) have a finitely presented group with two different cones, and Osin
and Ould Houcine (arXiv 1108.2100) have one with infinitely many, without CH.

**The picture.** `Γ` has a central subgroup that is an infinite sum of cyclic groups of prime order, placed
at very different distances. At the scales `d_S` one sees of it exactly the compact group
`K = ∏_{p ∈ S} Z/p`. Its cosets are walls in the cone: remove one of them, and the cone falls into
uncountably many pieces. No smaller set does this. So the topology of the cone knows
these walls. Now shuffle the points of the cone so that every wall stays where it is. As the cone
is connected and a wall is a Cantor set, the only way is to move all walls by the same element of `K`. So
the cone knows the group `K`, and with it the set `S`.

**A principle.** Sections 4 and 5 of the proof use little about `Γ`. Suppose that a central subgroup
becomes a compact group `K` in the cone. Suppose also that the cone without a coset of `K` has
uncountably many pieces, and that from every point of this coset a path leads into each piece
that lies in the piece except for its starting point. Then the cosets of `K` are determined by the topology of the cone. If `K` is totally
disconnected, then the topology of the cone also determines `K` as a group.

**Credit.** The plan follows Osin and Ould Houcine: a central extension of a small cancellation group,
an embedding into a finitely presented group that keeps the centre, and separators of the cone. They count the
points of the smallest finite separators; that a finite central subgroup of the cone gives such
separators is due to Olshanskii, Osin and Sapir (arXiv math/0701365, Theorem 5.8). Cornulier and
Tessera (arXiv 1203.4696) read a central subgroup off the fundamental group of the cone of the quotient, and
they have infinite compact groups as cones of central subgroups. New here, as far as we know, are infinite
compact separators, the way back from the topology of the cone of `Γ` to the group `K`, and the
embedding with three copies in section 2. There a central element of length `r` in `Γ` is a product of
central elements of length at most `2r` in the small group. The embedding rests on a theorem of
Olshanskii.

## Status

Proved in `finitely-presented-group-with-continuum-many-cones-proof`. One AI agent that had not seen the work
read the proof. Its first verdict was "needs changes"; the repair replaced section 2, and the same
agent read the new version and found no error. No human expert has checked it. The proof
relies on the theorem of Olshanskii, which we know only as it is quoted by Osin and Ould Houcine. Our web
searches found no earlier answer; we had no complete citation index.
