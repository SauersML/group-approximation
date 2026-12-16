---
rg: 2
id: sofic-random-subgroups-form-a-poulsen-face
kind: claim
title: The random subgroups of a free group that finite actions imitate form a closed face with a Poulsen part, and a typical ergodic random subgroup of infinite index cannot be imitated
distinct_from:
  co-sofic-irs-carry-no-strict-design: "That is a property of single random subgroups that can be imitated. This is about the shape of the set of all of them."
  sofic-and-hyperlinear-worlds-have-one-shape: "That is the same question for traces, and the comparison of the two."
---

**Status (2026-12-16).** Written proof by an AI agent, checked by one AI reader. No human expert and no proof assistant has checked it.

Let `F` be a free group of finite rank `r >= 2`. An *invariant random subgroup* is a probability measure on the compact space `Sub(F)` of subgroups that is invariant under conjugation. They form a compact convex set `IRS(F)`, which is a simplex; its extreme points are the ergodic ones. A finite set `X` with an action of `F` gives a point `mu_X`: the stabilizer of a random point of `X`. Let `S` be the set of all limits of such points: the random subgroups that finite actions imitate (*co-sofic* in the literature). It is closed and convex. For a normal subgroup `N` the point mass at `N` is in `S` if and only if `F/N` is sofic.
Let `IRS_i(F)` be the set of those that have infinite index with probability 1, and `S_i = S ∩ IRS_i(F)`. A *Poulsen simplex* is a metrizable simplex with more than one point in which the extreme points are dense. By Lindenstrauss, Olsen and Sternfeld there is only one, up to affine homeomorphism.

**Theorem 1 (`S` is a face).** `S` is a closed face of `IRS(F)`. So a random subgroup can be imitated if and only if almost every ergodic component of it can.

**Theorem 2 (the finite points are islands).** For a subgroup `H` of finite index let `mu_H` be the uniform measure on its conjugates. The points `mu_H` are isolated in the set of extreme points of `IRS(F)`. So `IRS(F)` is not a Poulsen simplex. `IRS_i(F)` is a closed face, and every point of `IRS(F)` is, in exactly one way, a mixture of points `mu_H` and one point of `IRS_i(F)` (which is not determined if its weight is 0).

**Theorem 3 (the infinite part).** `IRS_i(F)` is a Poulsen simplex (Bowen), and `S_i` is a Poulsen simplex too. The points `mu_H` accumulate exactly at the points of `S_i`.

**Theorem 4 (how big the outside is).** `S` is nowhere dense in `IRS(F)`, and `S_i` is nowhere dense in `IRS_i(F)`. The ergodic points of `IRS_i(F)` outside `S` form a dense open subset of all ergodic points of `IRS_i(F)`. The closure of the set of ergodic points outside `S` is all of `IRS_i(F)`.

**Theorem 5 (only one shape).** For two free groups of finite rank at least 2 there is an affine homeomorphism between the simplices `IRS(F)` that carries `S` to `S`.

**The picture.** Take a Poulsen simplex: a convex body in which the corners are everywhere. In it lies a second one, as a face without inside points. This is the part `S_i`. Around the smaller one there is a cloud of isolated corners, one for each finite transitive action, that comes close to every point of the smaller one and to no other point of the larger one. `S` is the closed convex hull of the cloud and the smaller simplex.

**In plain words.** A random infinite-index subgroup chosen "typically" in the sense of Baire cannot be imitated by finite actions. Every random subgroup of infinite index, also one that can be imitated, is a limit of ergodic ones that cannot. But near a finite transitive action there is no other ergodic random subgroup at all.

**What goes in.** Theorem 4, and through it the proof of Theorem 5, need one random subgroup that finite actions do not imitate, for example the point mass at `N` for a nonsofic group `F/N` with two generators. Such a group exists: Brin's group `2V` embeds in one (`brin-2v-trivial-maps-to-matrix-ideal-quotients`). That `S` is not everything was proved before by L. Bowen, M. Chapman, A. Lubotzky and T. Vidick, https://arxiv.org/abs/2408.00110, with a second paper by Bowen, Chapman and Vidick, https://arxiv.org/abs/2501.00173 (the Aldous--Lyons conjecture is false).

**What was known.** That the points `mu_H` are isolated among the ergodic ones is in Section 1.2, and Theorem 3 for `IRS_i(F)` is Theorem 4.1, of L. Bowen, *Invariant random subgroups of the free group*, https://arxiv.org/abs/1204.5939; the proof page has another proof. The easy half of Theorem 1, from the components to the mixture, and the choice of transitive actions for an ergodic limit are in Section 2 of A. Levit and A. Lubotzky, *Infinitely presented stable groups and invariant random subgroups of metabelian groups*, https://arxiv.org/abs/1909.11842. Close analogues: for equivalence relations, soficity passes to invariant subsets of positive measure (L. Cordeiro, https://arxiv.org/abs/1608.05608, Proposition 3.2); for traces, see `sofic-and-hyperlinear-worlds-have-one-shape`. Web searches on 2026-12-16 (the queries are in the review) found no statement of the other half of Theorem 1, of Theorem 3 for `S_i`, or of Theorems 4 and 5. Only excerpts were read, and no priority is claimed.
