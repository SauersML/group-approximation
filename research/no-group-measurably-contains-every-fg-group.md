---
rg: 2
id: no-group-measurably-contains-every-fg-group
kind: claim
title: "For every countable list of countable groups and of bounded-degree graphs there is a finitely generated group that is not a measure subgroup of any group in the list and has no regular map to any graph in the list"
distinct_from:
  every-fg-group-can-be-forced-into-a-qi-class: "There one given group is made visible from far away. Here no single group, and no single graph, can receive all finitely generated groups, not even in a measured or coarse sense."
  quasi-isometry-of-groups-is-universal-k-sigma: "That measures how hard it is to tell shapes apart. This says that no shape is large enough to hold all others."
artifacts:
  - research/artifacts/shapes/no-measurably-universal-group-proof.md
---

*Written, and read once by a second AI agent; one gap was found and repaired, and the repair has not yet been read.*

**In plain words.** Is there one group so large that every finitely generated group fits into it? As a subgroup: no, there are too many groups. But one may be more generous. Fit it in only coarsely, so that distances are respected roughly. Or only at random: throw the group into the big one by dice, so that each single step is probably short and each place is probably used only a few times. This generous sense is that of measure equivalence. The answer is still no. The reason is a count. A graph with `n` points and at most three edges at each point can be drawn in about `n^(n/8)` ways or more. But a map into a fixed group, where steps are short and places are used a few times, can be described with a bounded number of choices per point, so it only sees `C^n` graphs. A few mistakes in a hundred do not change this.

**Words.** Let `K`, `G` be countable groups. `K` is a *measure subgroup* of `G` if there are commuting, free, measure-preserving actions of `K` and `G` on a standard sigma-finite measure space, each with a fundamental domain, the one of `G` of finite measure. (This is Definition 2.4 in T. Delabie, J. Koivisto, F. Le Maitre and R. Tessera, *Quantitative measure equivalence between amenable groups*, https://arxiv.org/abs/2002.00719.) Examples: subgroups of `G`; every subgroup of every group that is measure equivalent to `G`; every `K` that has a free action preserving a probability measure whose orbits lie inside the orbits of such an action of `G`. A map `f` from a connected graph to a graph is *regular* if there are `L`, `m` such that neighbours go to points at distance at most `L`, and no point is hit more than `m` times. Examples: coarse embeddings of graphs of bounded degree, so inclusions of finitely generated subgroups and quasi-isometries.

**Theorem.** Let `G_1, G_2, ...` be countable groups, and let `X_1, X_2, ...` be graphs with countably many points, each of bounded degree. There is a finitely generated group `K` such that

1. `K` is not a measure subgroup of any `G_j`;
2. there is no regular map from `K` to any `X_j`.

`K` can be chosen simple and with two generators.

**Consequences.**

- *There is no me-universal group.* That is: there is no finitely generated `G` such that every finitely generated `K` is a subgroup of some finitely generated `H` that is measure equivalent to `G`. This is Conjecture 1.2 in S. Thomas, *On groups with isomorphic Cayley graphs* (preprint, https://sites.math.rutgers.edu/~sthomas/More-Cayley.pdf). The same holds for countably many `G` together.
- *No graph of bounded degree contains all groups coarsely,* with or without symmetry.
- *There is a tower of length omega_1.* There are two-generated groups `G_a`, for all countable ordinals `a`, such that `G_a` is a subgroup of `G_b` for `a < b`, but `G_b` is not a measure subgroup of `G_a` and has no regular map to it.
- *Numbers do not see size.* Let `psi` be a Borel function from marked finitely generated groups to the real numbers, or to sequences of real numbers, that depends only on the isomorphism class. Then one of the sets `{psi = r}` is not covered by countably many measure equivalence classes, and not by countably many quasi-isometry classes. (Thomas's argument with cones of Turing degrees gives an `r` such that every finitely generated group is a subgroup of a group with `psi = r`; now use the theorem.)

**The limits.** For finitely presented `K` the statement is false: by Higman there is a finitely presented group that contains all of them. For finite graphs in place of `K` part 2 is false too: the disjoint union of all finite graphs of degree at most three has bounded degree and countably many points. So one really needs one infinite connected object with a base point that can be moved.

**What was known, and what is added.** R. Tucker-Drob, *Obstructions to coarse universality for finitely generated groups*, https://arxiv.org/abs/2607.00963 (July 2026), proved for graphs with a finitely cobounded coarse quasi-action, for instance Cayley graphs, that some finitely generated group has no coarse embedding in them, and his proof gives this for regular maps, too. With it he proved Thomas's Conjectures 1.8 (no quasi-isometry class is universal) and 1.11 (no Cayley graph is universal). The method, a count of finite graphs against a labelling theorem of Osajda, is in that paper, and it should be credited for it. Added here for part 1: a measure subgroup gives maps of finite graphs that are good up to a small proportion of errors (Lemma 4). This is the new step; given his count, the count with errors takes a few lines. Added for part 2: the graph needs no symmetry, because the symmetry of `K` can be used instead; this is a short change of his argument. A. Ioana and R. Tucker-Drob, https://arxiv.org/abs/2512.04531, proved in another way that measure equivalence of finitely generated groups is not smooth; Thomas had derived this from Conjecture 1.2. A text search in both papers found no mention of part 1 or of Conjecture 1.2; they were not read in full. On 16 December 2026 we made eight web searches around part 1 and around part 2 without symmetry, and found no earlier answer; mostly excerpts were read, and no priority is claimed.

**Status.** The proof is written out in full (`research/artifacts/shapes/no-measurably-universal-group-proof.md`) by an AI agent. A second AI agent, `qi-reader-3`, has read it line by line and found one gap, in the use of a published theorem: the embedding theorem for small cancellation graphs was applied to graphs with dead ends, which its source does not cover. The text is repaired (the graphs `Theta_i^+` in section 4). Until the reader has seen the repair, the proof is not entered as a route. No human expert and no proof assistant has checked it.

## Attempts

- *Property (T) and separability.* Uncountably many quotients of one Kazhdan group cannot all sit in one separable finite von Neumann algebra (Ozawa). This does not settle part 1 directly: the space on which `G` acts changes with `K`, so there is no fixed separable algebra, and closeness in distribution of two cocycles does not give a joint space on which they are close.
- *Random maps into graphs without symmetry.* Not covered. After a few percent of the edges are thrown away, the pieces of the finite graph lie at unknown places of the target. In a group they can be moved to the identity. In a graph without symmetry one would have to count places as well.
