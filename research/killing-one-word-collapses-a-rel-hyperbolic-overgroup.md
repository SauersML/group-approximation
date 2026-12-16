---
rg: 2
id: killing-one-word-collapses-a-rel-hyperbolic-overgroup
kind: claim
title: "All or nothing: in a class of finitely presented groups closed under free products and relative hyperbolicity, either the uniform word problem is solvable or no Markov property is decidable"
distinct_from:
  adian-rabin-transform-for-mf: that is the classical chain of HNN extensions for one property, with no control of geometry; this is a single small cancellation step, as used by Coulon and Gruber for periodic groups, whose output is hyperbolic relative to the input group, so that Dehn functions and similar data survive.
  common-decidable-hosts-iff-uniform-word-problem: that compares uniform word problems with common overgroups; this compares them with the recognition of properties.
---

**ESTABLISHED (2026-12-16)** by `one-word-collapse-by-small-cancellation-proof`. **Credit.** The idea of a group that
collapses when one word dies is Rabin's. That small cancellation over a free product does it in one step is in R. Coulon and
D. Gruber, *Small cancellation theory over Burnside groups*, [arXiv:1705.09651](https://arxiv.org/abs/1705.09651), proof of
Theorem 2.9. They use it for groups that satisfy `x^n = 1`. What we add is that the overgroup is hyperbolic relative to the
given group, so that its Dehn function is controlled, and Part 2.

**1. The collapse.** There is an algorithm that takes a finite presentation of a group `Γ` and a word `c` in its generators,
and writes down a finite presentation of a group `D(Γ, c)` such that

- if `c = 1` in `Γ`, then `D(Γ, c)` is trivial;
- if `c ≠ 1` in `Γ`, then `Γ` embeds in `D(Γ, c)`, and `D(Γ, c)` is hyperbolic relative to `Γ`. If `f` is an isoperimetric
  function of `Γ` with `f(a) + f(b) ≤ f(a + b)`, then `f` is one for `D(Γ, c)`, up to the usual equivalence.

**2. All or nothing.** Let `𝒞` be a class of finitely presented groups, closed under isomorphism, with these properties: it
contains the trivial group and some nontrivial group; it is closed under free products of two groups; and a finitely
presented group that is hyperbolic relative to a member is a member. A problem is *solvable on `𝒞`* if some algorithm gives
the right answer for every finite presentation of a group in `𝒞`. On other inputs it may do anything. The following are
equivalent.

- (a) The uniform word problem is solvable on `𝒞`.
- (b) It is solvable on `𝒞` whether the group is trivial.
- (c) Some Markov property of `𝒞` is solvable on `𝒞`.

Here a property `P` of groups in `𝒞`, invariant under isomorphism, is a *Markov property of `𝒞`* if some group `A_+` in `𝒞`
has `P`, and some group `A_-` in `𝒞` embeds in no group in `𝒞` that has `P`.

**Where it applies.** The finitely presented groups with Dehn function at most `K n^d` for some `K`, for a fixed `d ≥ 1`,
form such a class. So do the finitely presented groups with solvable word problem.
