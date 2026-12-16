---
rg: 2
id: sofic-semidirect-product-closure-fails
kind: claim
title: Soficity is not closed under semidirect products of sofic groups
invalidates:
  - linton-shell-sofic-via-generic-semidirect-closure
distinct_from:
  kun-thom-nonsofic-wreath: that records the external theorem and its explicit Kazhdan pair, with the infranormality hypothesis and the realizing family; this is the one permanence consequence drawn from it — a closure property of the class of sofic groups — stated so that routes assuming that closure can be killed by reference rather than by re-deriving the counterexample.
  relative-soficity-extension-theorem-withdrawn: that is a bibliographic fact about an unavailable claimed theorem; this is a refutation, with counterexamples in hand. A route killed by that one might still be true; a route killed by this one is false.
  sofic-radical-soficization: that concerns the sofic radical construction and what soficization does to a group; this is a bare closure-failure statement about semidirect products and involves no radical.
artifacts:
  - research/artifacts/one-relator-soficity-audit-2026-08-17.md
---

ESTABLISHED, as a corollary of [[kun-thom-nonsofic-wreath]].  There exist
groups `N` and `Q`, both sofic, and an action `α : Q → Aut(N)`, with

    N ⋊_α Q   not sofic .

Indeed one may take `N` **amenable** and `Q` **residually finite**: Kun--Thom's
Theorem A gives an infranormal non-normal Kazhdan pair `Γ < G` for which

    ( ⊕_{G/Γ} Z/2Z ) ⋊ G

is not sofic, and by their Theorem E the acting group `G = EL_r(R) ⋊ SL_d(Z)` is
residually finite, hence sofic, while the lamp group `⊕ Z/2Z` is abelian, hence
sofic.  ∎

So there is no blanket theorem "`N` sofic and `Q` sofic implies `N ⋊ Q` sofic",
and none is coming: the failure is not marginal but sits at the strongest
available hypotheses on both factors.

## Why it is stated separately from the source theorem

Because it is the form the rest of this graph consumes, and because the gap
between the two statements is where mistakes happen.  Reading Kun--Thom as "some
exotic wreath products are nonsofic" invites the thought that a *tame* semidirect
product — say, one with a **free** acting group — is safe by default.  It is
not safe: `extensions-by-free-groups-need-not-be-hyperlinear` gives a sofic group
with an action of the free group of rank 2 whose semidirect product is not sofic.
Any route that wants soficity of
a semidirect product must produce the models, or invoke a permanence theorem
whose hypotheses are checked, not assume closure.

That is exactly the discipline the Linton shell needs.
[[one-relator-soficity-localizes-at-rational-derived-stage]] delivers
`E ≅ R ⋊_α F₀` with `F₀` free; the temptation is to declare `E` sofic the moment
`R` is, and this claim is the reason that is illegal.  The route it kills is
[[linton-shell-sofic-via-generic-semidirect-closure]].

## What is left standing

Changed on 2026-12-16.  This page used to say that a theorem restricted to
**free** acting groups is not excluded, and that no counterexample with free `Q`
is known.  There is one now:
[[extensions-by-free-groups-need-not-be-hyperlinear]] gives a locally residually
finite `N` and an action of the free group of rank 2 such that the semidirect
product is not hyperlinear, so not sofic.  The same holds for every acting group
that contains a nonabelian free group.  So a generic closure theorem for free
acting groups, which would have settled [[linton-shell-sofic]], is false.

What is left are theorems with a hypothesis on `N` or on the action.  Amenable
acting groups are safe for every `N`, and finitely generated residually finite
`N` are safe for every sofic acting group
([[fg-rf-kernel-split-extensions-preserve-soficity]]).  The realistic conditional
form for the Linton shell is the Alekseev--Bradford one — soficity of the
*action*, not just of the factors — which is what
[[linton-radical-free-action-sofic]] asks for.

J. Son, arXiv:2610.02213v3 (16 October 2026), claims that every one-relator group
is sofic. The proof uses no general theorem about free acting groups, so it does
not conflict with the counterexample above. It was not checked here.
