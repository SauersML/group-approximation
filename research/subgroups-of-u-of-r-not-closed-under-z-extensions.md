---
rg: 2
id: subgroups-of-u-of-r-not-closed-under-z-extensions
kind: claim
title: "There is a countable group that embeds in the unitary group of the hyperfinite II_1 factor and has an automorphism such that the semidirect product by Z does not embed there (from a text contributed by Banica)"
---
**In plain words.** A countable group may or may not be isomorphic to a group of unitaries in the hyperfinite II_1 factor `R`. Amenable groups and residually finite groups are. This property can be lost when one adds a single new element that acts on the group by an automorphism.

**Source.** Contributed by Teo Banica: *Product actions and Bernoulli shifts for discrete quantum groups*, <https://hexagonmath.org/abs/2612.01568v1>, 13 December 2026, Theorem 10.6. By the source the text was written by GPT and Claude with help from Teo Banica; Hexagon marks it "Primarily AI-generated text. Human understanding: some parts".

**Status.** Proved on the route below, which writes the proof of the source out in our words. It uses the theorem of Robertson, `kazhdan-groups-have-compact-image-in-u-of-r`, and Kazhdan's theorem that `SL_4(Z)` has property (T). No Lean, not refereed.

## Statement

There are a countable group `Λ` and an automorphism `θ` of `Λ` such that `Λ` embeds in `U(R)` and the semidirect product `W = Λ ⋊_θ Z` does not.

Moreover `W = A ⋊ Γ`, where `A` is a direct sum of groups of order two indexed by a countable set `I`, and `Γ` is a finitely generated group that acts on `A` by a transitive action on `I`. The group `Γ` embeds in `U(R)` too, and so does `A`.

So the class of countable subgroups of `U(R)` is not closed under semidirect products by `Z`, and not under semidirect products `A ⋊ Γ` with `A` abelian.

## Left open by the source

**Question 10.4 there.** For which countable subgroups `Γ` of `U(R)` does the wreath product `(Z/2) ≀ Γ` embed in `U(R)`? By the source it does for residually amenable `Γ` and for `Γ` with property (T); for the second case see `permutational-wreath-products-in-u-of-r`. In the example above the action on `I` has nontrivial stabilizers, so it does not decide the question.
