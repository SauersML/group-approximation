---
rg: 2
id: contracting-groups-are-exact
kind: claim
title: "Question: is every finitely generated contracting self-similar group exact? The groups that are not amenable are the first real test"
distinct_from:
  amenable-groupoid-full-groups-are-exact: "That asks it for all topological full groups of amenable Hausdorff groupoids, and contains the exactness of Thompson's group F. This asks it for contracting groups only, also when the groupoid is not Hausdorff."
  contracting-group-that-is-not-amenable: "That gives the groups for which the question is not trivial."
---

**OPEN.** A countable group is *exact* if it has a topologically amenable action on some compact space (this is one of several equivalent definitions). Amenable groups are exact. As long as every contracting group could have been amenable, exactness was no separate question for them. Now it is: `contracting-group-that-is-not-amenable`, `three-marked-letters-are-not-amenable`, `multispinal-groups-need-not-be-amenable` and `expanding-covering-with-nonamenable-monodromy-group` give contracting groups that are not amenable.

**Why the obvious space does not help.** The group acts on the space of infinite words and preserves the uniform probability measure there. An amenable action with an invariant probability measure exists only for amenable groups. So a proof needs another compact space.

**Why the amenable groupoid does not decide it.** The groupoid of germs on infinite words is amenable for every contracting group (Nekrashevych; Miller and Steinberg, [arXiv:2409.02359v4](https://arxiv.org/abs/2409.02359v4), Corollary 2.24). But it forgets the elements that are trivial near a point `w`. For the group `G` of `contracting-group-that-is-not-amenable` these elements contain, for every letter `x` that is not the first letter of `w`, the copy of `G` that acts behind `x`. So an attempt to reduce exactness of `G` to stabilizers of points leads back to `G`. The page `amenable-groupoid-full-groups-are-exact` describes the same circle for Thompson's group `V`.

**What a positive answer would give.** Every contracting group acts properly and with compact quotient on its limit `G`-space. Exactness would be a statement about the coarse geometry of these spaces.

**What a negative answer would give.** A contracting group that is not exact would lie in a finitely presented simple group (Belk and Matucci, [arXiv:2405.10234v1](https://arxiv.org/abs/2405.10234v1), abstract: every contracting self-similar group embeds into a finitely presented simple group), which then is not exact either.

**Source.** The question is ours. One web search on 16 December 2026 found nobody who asks or answers it.
