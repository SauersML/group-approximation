---
rg: 2
id: blurred-finite-models-of-rigid-groups-are-exact
kind: claim
title: "If a group can be recognized from far away, then finite networks that look like it through blurred glasses exist only if it is sofic"
distinct_from:
  rigid-graphs-are-limits-iff-their-group-is-sofic: "There finite graphs have exactly the same small balls as a graph with a discrete symmetry group. Here the balls agree only up to a fixed distortion, and the group has to be rigid for quasi-isometries."
  unlabelled-cayley-soficity-gives-finite-by-sofic: "That is about exact unlabelled balls and finite normal subgroups; here distances may be wrong by a fixed factor."
---

**In plain words.** A group is sofic if there are finite networks whose surroundings, at almost all places, look exactly like the group, with the names of the steps. Being sofic cannot be seen from far away: there are two groups with the same network of steps, one sofic and one not (`soficity-not-visible-in-unlabelled-cayley-graphs`, given a preprint of Thom). So let us ask only for what far-away eyes can check: finite networks whose surroundings look like the group *up to a fixed distortion*, a fixed factor and a fixed error in all distances. This blurred notion is the same for all groups that look the same from far away. Is it empty, does every group have blurred finite models? No.

**Definition.** Let `G` be a finitely generated group with a word metric, `C >= 1`, `R >= 1`, and let `z` be a vertex of a graph `Z`. We say that `z` *sees `G` up to radius `R` with distortion `C`* if there is a map `phi` from the ball `B_Z(z,R)` to `G` with

- `d(x,y)/C - C <= d(phi(x),phi(y)) <= C d(x,y) + C` for all `x, y` in the ball (distances in `Z` and in `G`);
- every point of `G` at distance at most `R/C - C` from `phi(z)` is at distance at most `C` from the image of `phi`.

`G` is *coarsely sofic* if there are `C` and `Delta` such that for all `R` and all `eps > 0` there is a finite graph `Z`, with at most `Delta` neighbours at each vertex, in which all vertices except a share `eps` see `G` up to radius `R` with distortion `C`.

**First facts.** Sofic groups are coarsely sofic. If `G` and `H` are quasi-isometric and one is coarsely sofic, so is the other. So every group that is quasi-isometric to a sofic group is coarsely sofic, for example Deligne's extensions of `Sp(2g,Z)` by `Z/m`, which are not sofic for `g >= 5`, `m >= 3` (given Thom).

**Theorem.** Let `G` be rigid from far away, as defined in `finite-asdim-groups-embed-in-qi-rigid-groups`. Then the following are equivalent:

1. `G` is coarsely sofic;
2. `G` is sofic;
3. some group that is quasi-isometric to `G` is sofic.

**Corollary (no network looks like it).** There is a torsion-free hyperbolic group `G` with a finite classifying space that is not coarsely sofic: for all `C` and `Delta` there are `R` and `eps > 0` such that in every finite graph with at most `Delta` neighbours at each vertex more than a share `eps` of the vertices do not see `G` up to radius `R` with distortion `C`. In particular, if `Y` is a connected graph of bounded degree that is quasi-isometric to `G`, then no choice of a random root makes `Y` a local (Benjamini-Schramm) limit of finite graphs of bounded degree.

(Here `G` is the group of `qi-classes-with-no-group-that-can-be-imitated`, part 1. It contains the nonsofic group of Sandhu and Thom, https://arxiv.org/abs/2610.24836.)

**What decides it.** So the view from far away does decide something about imitation: whether blurred finite models exist. For rigid groups this is the same as being sofic. For some other groups, such as Deligne's extensions, it is weaker.

**Open questions.**

1. Is every coarsely sofic group quasi-isometric to a sofic group? The theorem says yes for rigid groups.
2. Is Brin's group `2V` coarsely sofic? It is not sofic, and we do not know which groups are quasi-isometric to it.
3. What is the right blurred notion for matrices, in place of finite networks?

**What was known.** We searched this repository and the web (four short searches) on 16 December 2026 and found no notion of this kind. Near it are: A. Timar, https://arxiv.org/abs/1103.4968 (exact balls without labels); V. Alekseev and M. Finn-Sell, https://arxiv.org/abs/1608.02242 (the coarse geometry of exact sofic approximations). Only excerpts were read, and no priority is claimed.

**Status.** Written proof by an AI agent, checked by one AI reader; a few missing words named in the review were added afterwards. No human expert and no proof assistant has checked it. The corollary uses the preprint of Sandhu and Thom.
