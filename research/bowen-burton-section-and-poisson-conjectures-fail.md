---
rg: 2
id: bowen-burton-section-and-poisson-conjectures-fail
kind: claim
title: "A locally compact group need not be sofic if the equivalence relation of a section of one of its free actions is sofic, or if that of its Poisson process is: two conjectures of Bowen and Burton fail for a group of 5 by 5 matrices with one p-adic entry"
distinct_from:
  irrational-clock-groups-are-not-sofic: "That proves that the group is not sofic. This proves that two equivalence relations attached to it are sofic, which contradicts the two conjectures."
  sofic-free-actions-are-soe-invariant: "That is the tool used here to compare relations; it is about discrete groups."
artifacts:
  - notes/new-branches/clocks-without-finite-worlds.md
---

**In plain words.** For a discrete group, finite models can be read from any free action that preserves a probability: if its orbits can be imitated by finite things, so can the group. Bowen and Burton conjectured the same for locally compact groups, where one looks at a slice of the action, or at a random scattering of points in the group. This is not so. A slice does not notice whether the finite models are exactly right or only right up to very small errors, but the group does.

**The group.** Let `p` be a prime, and let `G_p` be the group of matrices `(1 x t; 0 g y; 0 0 1)` with `g` in `SL_3(Z)`, `x, y` in `Z^3` (discrete) and `t` in the `p`-adic integers `Z_p`. It is locally compact and unimodular, and it is not sofic (`irrational-clock-groups-are-not-sofic`).

**Theorem.**
1. Let `L_p` be the compact group of the same matrices with `g` in `SL_3(Z_p)` and `x, y, t` over `Z_p`. The group `G_p` acts on `L_p` by left multiplication, freely, and preserves Haar measure. The set `S` of all matrices in `L_p` with `t = 0` is a complete lacunary section, and the relation "in the same `G_p`-orbit" on `S`, with its natural measure, is sofic.
2. Let `Omega_1` be the space of locally finite subsets of `G_p` that contain the identity, with the Palm measure of the Poisson process of intensity Haar measure, and let two of them be equivalent if they are translates of each other. This relation is sofic.

**The same slice for two groups.** The group `Q x Z_p`, with `Q = SL_3(Z) x| (Z^3 + Z^3)`, is sofic, because `Q` is a residually finite lattice in it. It acts freely on `(L_p/Z_p) x Z_p`, and on the section `(L_p/Z_p) x {0}` one sees the same relation as in part 1. So one relation belongs to a sofic and to a nonsofic group: from the relation of a section alone one cannot tell.

**The printed conjectures.** L. Bowen and P. Burton, *Locally compact sofic groups*, Israel J. Math. 251 (2022), [arXiv:2106.09118v3](https://arxiv.org/abs/2106.09118).
- Page 30, Problem 18: "We conjecture: if there exists a pmp action G↷(X,µ) and a section S ⊂ X as above such that the discrete measured equivalence relation (S,ν,R^S_G) is sofic then G is sofic." By part 1 this fails for `G_p`.
- Page 31, Problem 19, for the relation of part 2: "We conjecture that G is sofic if and only if this measured equivalence relation is sofic." (They describe the measure in words, as the Poisson process conditioned to contain the identity; the usual name for it is Palm measure.) By part 2 the direction "if" fails for `G_p`. The direction "only if" is true: `poisson-relation-of-a-sofic-group-is-sofic`.

**What may be true instead.** The relations see a group only up to small errors. So a natural repair is to allow small errors in the finite models too, that is, partial actions that are right up to `delta` in a metric of the group (question 3 in `irrational-clock-groups-are-not-sofic`). For discrete groups nothing changes. For totally disconnected groups one can ask, for each compact open subgroup, for models in which the action is right modulo this subgroup. The group `G_p` has such models, and even perfect ones.

**What it rests on.** Property (T) for `SL_3(Z) x| Z^3` and Kun's theorem, [arXiv:1606.04471](https://arxiv.org/abs/1606.04471), through the page on `G_p`. No preprint of 2026.

**Searched** on 16 December 2026: this repository, the titles of OpenAI's public list, and three web searches (the conjecture on sections, Poisson processes and sofic relations, nonsofic locally compact groups). We found no earlier answer. No priority is claimed.

Proof in `bowen-burton-section-and-poisson-conjectures-fail-proof`.
