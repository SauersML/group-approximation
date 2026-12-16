---
rg: 2
id: some-finite-lattice-is-no-subgroup-interval
kind: claim
title: "Some finite lattice is neither the lattice of subgroups between two finite groups nor the congruence lattice of a finite algebra (OpenAI)"
distinct_from:
  subgroup-intervals-of-finite-groups-undecidable: "that says that no algorithm recognizes these intervals; this says that some finite lattice is not one of them."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A negative solution to the finite lattice representation problem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/paper.pdf), 24 September 2026, Theorems 1.1 and 1.2.

**Statement.**

1.  There is a finite lattice that is not isomorphic to `[H, G] = {X : H <= X <= G}` for any finite group `G` and any subgroup `H`.
2. There is a finite nonempty lattice that is not isomorphic to the lattice of all congruences of any finite nonempty algebra, with any finite list of operations.

The lattice of part 2 also serves for part 1, because `[H, G]` is the congruence lattice of the finite `G`-set `G/H`. The converse is not claimed: part 2 follows from part 1 by a theorem of
Palfy and Pudlak about all finite lattices at once.

**The question it answers.** The finite lattice representation problem: is every finite lattice the congruence lattice of a finite algebra? The answer is no.

**What it gives us.** The restriction to finite groups can be weakened to finite index. If `H` has finite index in any group `G`, let `N` be the intersection of the conjugates of `H`. It is normal of finite index, and `[H, G]` is
isomorphic to `[H/N, G/N]`. So the lattice of part 1 is not `[H, G]` for any group `G` and any subgroup `H` of finite index.

**What it leaves open.** The paper gives no explicit size for the lattice. A second paper of the same day (`subgroup-intervals-of-finite-groups-undecidable`) describes a smallest lattice for part 2 by formulas that contain a Busy Beaver number.
