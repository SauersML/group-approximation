# What else can a group be that finite systems cannot imitate?

Some groups cannot be imitated by finite matrices (*not hyperlinear*; then also not by permutations, *not sofic*). Call such a group *bad* here. Which other properties can a bad group have? This page sorts the properties by the reason for the answer. It builds on [which classes of groups are safe](which-classes-are-safe.md), which has the sources for about thirty classes. New here: the sorting, and for each open cell whether we know an obstacle or whether nobody here has tried.

**The sorting.** A subgroup of a group that can be imitated can be imitated. So there are three kinds of properties.

- **For free.** Every countable group, or every one with some obvious property, lies in a group with property P. Then one bad group gives a bad group with P.
- **Passes to subgroups.** Then P has to be built in from the start.
- **Neither.** Each case is its own problem.

"The copying method" means the three criteria of this repository that use copies: [one cheap mirrored copy](../research/one-mirrored-cheap-copy-excludes-matrix-models.md), [a calming average](../research/calming-average-excludes-matrix-models.md), [copies of a perfect group](../research/nonhyperlinear-by-copies-of-a-perfect-group.md). "Rigidity" means the method of the first examples. Almost all entries were read by AI agents only, or rest on preprints; the linked pages say which.

## 1. For free

| Property | Why |
|---|---|
| simple, with two generators | [every countable group lies in such a group](../research/nonhyperlinear-existence-is-two-generator-simple.md) |
| finitely presented, trivial center, finitely many conjugacy classes | [every finitely generated group with solvable word problem lies in one](../research/every-wp-group-embeds-in-fp-conjugacy-finite-group.md); the bad group on the tree in Section 2 is finitely presented and simple, so its word problem is solvable |
| torsion-free, two generators, all elements except 1 conjugate | Osin's embedding theorem for countable torsion-free groups (2010; from memory), applied to a torsion-free bad group |
| left-orderable and simple, finitely generated | Darbinyan and Steenbock, quoted [here](../research/left-orderable-group-that-is-not-hyperlinear.md) |
| one end; all L2-Betti numbers zero | the product with `Z` |

## 2. Passes to subgroups

| Property | not sofic | not hyperlinear | If open: obstacle, or not tried? |
|---|---|---|---|
| amenable; residually finite; linear; residually nilpotent | impossible | impossible | |
| torsion-free | exists | exists | |
| left-orderable; even locally indicable | exists | [exists](../research/locally-indicable-not-hyperlinear-from-a-free-group-proof.md), eight generators | |
| acts faithfully on a tree with finitely many edges at each point | exists | [exists](../research/tree-group-of-degree-ten-is-not-hyperlinear.md), ten edges, finitely presented and simple | three edges: not tried |
| exact | exists | [exists](../research/exact-groups-need-not-be-hyperlinear.md) | |
| cohomological dimension at most 3 | exists | [exists](../research/fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three.md), by rigidity | |
| **cohomological dimension 2** | exists: Sandhu, Thom | **open** | obstacle for the copying method, under a mild condition (Section 4) |
| **no free subgroup of rank 2** | [exists](../research/ersoy-nonsofic-tarski-monsters.md): Ersoy | **open** | obstacle for the copying method (Section 4) |
| **every element has finite order** | exists: Ersoy | **open** | the same obstacle |
| **a law, for example finite exponent** | exists: Ersoy | **open** | the same obstacle |
| bi-orderable | open | open | obstacle for the copying method: [the central element becomes 1](../research/locally-indicable-group-that-is-not-hyperlinear.md) |
| Haagerup property | open | open | obstacle for the first two criteria: [N copies cost at least sqrt(N)](../research/haagerup-groups-pay-sqrt-n-for-copies.md) |
| orientation-preserving homeomorphisms of the line with finitely many linear or projective pieces | open | open | obstacle for the third criterion: [no infinite hotel](../research/piecewise-projective-groups-have-no-infinite-hotel.md). The first two need an element of order two, and no such homeomorphism has order two |
| C^1 diffeomorphisms of a closed interval | no answer found | no answer found | [restrictions](how-smooth-can-a-bad-group-be.md) for the third criterion, but no general obstacle; our three ordered examples do not act in this way. The first two criteria need an element of order two, and no such map has order two |
| the same, with derivatives that satisfy a Hölder condition, for example C^2 | no answer found | no answer found | obstacle for the third criterion: [the central element becomes 1](../research/independent-switches-exclude-hoelder-derivatives.md) |

## 3. Neither

| Property | not sofic | not hyperlinear | If open: obstacle, or not tried? |
|---|---|---|---|
| **hyperbolic** | [exists](../research/torsion-free-nonsofic-hyperbolic-group.md): Sandhu, Thom | [**open**](../research/nonhyperlinear-hyperbolic-group.md) | obstacle for the copying method (Section 4) |
| CAT(0); automatic | exists: the same group | no answer found | CAT(0): the same obstacle, under a mild condition. Automatic: not tried |
| all proper subgroups can be imitated | exists: Ersoy | open | [what such a group must look like](../research/minimal-nonhyperlinear-group-structure.md); no obstacle known |
| few relations, two generators | exists | [exists](../research/nonhyperlinear-groups-with-few-relators.md) with 13 relations; [impossible](../research/one-relator-groups-sofic.md) with one (Son, preprint) | 2 to 12: not tried |
| word problem solvable in polynomial time | no page | no page | not tried; the group on the tree with ten edges is a candidate |

**One cell decides several.** Suppose that some hyperbolic group is not hyperlinear. This is visible on a finite set of its elements. Hyperbolic groups that are not virtually cyclic have infinite torsion quotients, and quotients of finite exponent, in which the elements of a given finite set stay different (Gromov, Olshanskii, Ivanov; from memory, under conditions on the finite normal subgroups). Such a quotient is then not hyperlinear either. So this one group would also settle "every element has finite order", "a law" and "no free subgroup". For "not sofic" this way has been gone: [a periodic example](../research/periodic-minimal-nonsofic-group-unbounded-exponent.md) is a quotient of a hyperbolic group.

## 4. Why the copying method stops at the bold cells

All three criteria ask for an element `m` that exchanges a nonabelian group `A` with a second copy that commutes with it, and for rooms: elements that carry `A` to many places. [Three rooms are already too many](../research/three-rooms-contain-a-free-group.md): a group with this structure contains a free group of rank 2 and is not hyperbolic, and it contains any number of commuting copies of `A`. If `A` has an element no power of which is central in `A`, it contains `Z^n` for every `n`, so its cohomological dimension is infinite.

So the copying method never gives a torsion group, a group with a law, a group without free subgroups or a hyperbolic group. This says something about the method, not about these properties: for permutations all of them occur, by rigidity and small cancellation. The bold cells need rigidity for matrices inside a hyperbolic group, or a new idea.
