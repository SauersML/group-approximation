---
rg: 2
id: every-fg-group-embeds-in-a-qi-rigid-group
kind: claim
title: "Every finitely generated group is a subgroup of a finitely generated group that can be recognized from far away"
distinct_from:
  finite-asdim-groups-embed-in-qi-rigid-groups: "That is the first version, for groups of finite asymptotic dimension. This one has no hypothesis on the group."
---

**In plain words.** Two groups look the same from far away if they are quasi-isometric: distances agree up to a bounded factor and a bounded error. Usually very different groups look the same. Some groups are *rigid*: whoever looks like them from far away is the same group, up to finite index and finite kernels. The theorem says that every finitely generated group can be placed inside a rigid one. So whatever strange thing the small group does can be made visible from far away.

**Definitions.** `QI(G)` is the group of quasi-isometries `G -> G`, where two of them are the same if they are at finite distance. Left multiplication gives a homomorphism `G -> QI(G)`. We call a finitely generated group `G` *rigid from far away* if

- (a) `G -> QI(G)` is injective and its image has finite index;
- (b) for all `lambda >= 1, c >= 0` there is a number `D` such that every `(lambda,c)`-quasi-isometry `G -> G` at finite distance from the identity moves no point by more than `D`.

**Theorem.** Let `K` be a finitely generated group. Then `K` is a subgroup of a finitely generated group `G` that is rigid from far away. If `K` is finitely presented, or torsion-free, or hyperbolic, or has a finite classifying space, then `G` can be chosen with the same property (with all those that `K` has at the same time). By Higman, Neumann and Neumann every countable group is a subgroup of a finitely generated one, so it is a subgroup of a rigid one too.

**Consequence.** Let `G` be rigid from far away and let `H` be a finitely generated group that is quasi-isometric to `G`. Then `H` has a finite normal subgroup `N` such that `H/N` is isomorphic to a subgroup of finite index in `QI(G)`. So `H/N` and `G` have isomorphic subgroups of finite index.

**The construction in one line.** Take uniform lattices `P` and `Q` in the isometry group of the quaternionic hyperbolic plane, and let `Q` hold hands with `P` and with its translates `k_1 P, ..., k_r P`, where `k_1, ..., k_r` generate `K`: `G = (K * P) *_F Q` with a free group `F`. The lattices are seen from far away, each of them is stiff (Pansu), and two neighbours share so much that a map which fixes one of them fixes the other.

**Why no hypothesis is needed.** `K` may itself contain a piece that looks like the lattice `P`. Could a distortion move `P` into such a piece? No: the neighbours of `P` would have to follow, and theirs, and then the whole landscape would lie near one copy of `K`, which is too small.

**An example.** By Higman's embedding theorem there is a finitely presented group that contains every finitely presented group. So there is one that can be recognized from far away.

**What was known.** Rigidity of quasi-isometries of quaternionic hyperbolic spaces: P. Pansu, Ann. of Math. 129 (1989). Quasi-isometries of graphs of groups that respect the pieces: P. Papasoglu; L. Mosher, M. Sageev and K. Whyte, *Quasi-actions on trees II*, https://arxiv.org/abs/math/0405237. Rigid amalgams of closed hyperbolic manifold groups: A. Margolis, S. Shepherd, E. Stark and D. Woodhouse, https://arxiv.org/abs/2303.04843. Every countable group is the quasi-isometry group of some geodesic space: P. Heim, J. MacManus and L. Mineh, https://arxiv.org/abs/2601.06261; their Theorem B on graphs of rigid spaces is the nearest method that we know, but it needs rigid vertex spaces, and `K * P` is not rigid. We searched this repository and made about ten short web searches on 16 December 2026 and found no embedding theorem of this kind; only excerpts were read, and no priority is claimed.

**Status.** Written proof by an AI agent, checked by one AI reader; a few missing words named in the review were added afterwards. No human expert and no proof assistant has checked it.
