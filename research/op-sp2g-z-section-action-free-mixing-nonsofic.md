---
rg: 2
id: op-sp2g-z-section-action-free-mixing-nonsofic
kind: claim
title: For g at least 5 and m at least 3, the section action of Sp(2g,Z) attached to Deligne's extension modulo m is an essentially free, mixing p.m.p. action that is not sofic (given Thom's preprint)
distinct_from:
  op-finite-extension-sofic-iff-section-action-sofic: that is the general equivalence between soficity of a finite extension and of its section action; this applies it to one family of nonsofic extensions and adds mixing.
  mixing-free-nonsofic-action-of-sofic-group: that asks whether any sofic group has such an action; this names an explicit one, resting on an unrefereed preprint.
  soficity-not-visible-in-unlabelled-cayley-graphs: that uses the same nonsofic groups to compare Cayley graphs; this uses them to get an action of the quotient.
---

**Statement.** Let `g >= 5` and `m >= 3`. Let `E_g` be the inverse image of `Q = Sp(2g,Z)` in the universal cover of
`Sp(2g,R)`, let `C` be the infinite cyclic kernel of `E_g -> Q`, and put `W = E_g / mC` and `N = C / mC`, so `W/N = Q`. Let
`π : W -> Q` be the quotient map, and let `Ω` be the space of maps `s : Q -> W` with `s(q) ∈ π^(-1)(q)`, chosen independently
and uniformly, with `(w.s)(π(w)q) = w s(q)`. Then the action of `Q = Sp(2g,Z)` on the space `Ω/N` of `N`-orbits, given by
`π(w)Ns = N(w.s)`, is

1. essentially free and mixing;
2. not sofic, in the sense of Păunescu, arXiv:1002.0605, Definition 1.4.

More generally, no free p.m.p. action of `Sp(2g,Z)` of the form `X/N`, with `X` a free p.m.p. action of `W`, is sofic. In particular no
such action is weakly contained in a Bernoulli shift of `Sp(2g,Z)`.

**Trust.** Item 1 does not depend on the preprint. Item 2 and the last paragraph rest on the nonsoficity of `W`, which is a result of Thom,
https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), Remark after Corollary C, proved in its Section 5.2 and
imported here as `thom-deligne-extensions-nonsofic-in-genus-at-least-5`. As recorded there, one agent read
Sections 1.1 to 5.2 and found no error, taking the cited theorems as given; that is not peer review, and the preprint leans
on other recent preprints. That node is the place to look for the current state of the checking. If the preprint has a gap, item 2 and the last paragraph are open again.

**What it would mean.** `Sp(2g,Z)` is residually finite, so it is a sofic group with an explicit free mixing nonsofic
action. The nonsoficity comes from the extension and not from a fixed algebra of a Kazhdan subgroup, which cannot detect
mixing actions (`kazhdan-fixed-algebra-blind-to-subgroup-ergodic-actions`).

**Related.** For the same `g` and `m`, and under the same condition, `deligne-class-norm-bounded-below-in-genus-at-least-5`
says that the class of the extension has a uniform positive Hamming norm on all finite `Sp(2g,Z)`-actions.

**What does not follow.** Nothing is said about `SL_3(Z)`, or about `Sp(2g,Z)` for `g <= 4`. For `m = 2` the
corresponding section action is sofic in the finite-model sense of `op-finite-extension-sofic-iff-section-action-sofic`,
because the preprint notes that `E_g / 2C` is residually finite.
