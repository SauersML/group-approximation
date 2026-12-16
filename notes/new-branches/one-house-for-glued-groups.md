# One house: when do glued groups stay imitable?

*Written 2026-12-16. Names in code style are pages under `research/`.*

## The picture

Glue groups together along common subgroups, by amalgams and HNN extensions ([what these are, with proofs](../rooms-and-doors.md)), in the pattern of a graph. Draw a
room for every vertex group and a door for every edge. The two frames of a door are the two copies of the edge
group. When can the glued group be imitated by finite matrices or permutations, if every room can?

Ask two questions about the picture.

1. **One house.** Is there one group `A` that can be imitated and contains all rooms, so that for every door some
   element of `A` carries one frame to the other by conjugation, in the way the door prescribes?
2. **Visible walls.** Is every frame, as a subgroup of `A`, an intersection of subgroups of finite index?

## What the answers decide

| property | house needed? | is the house enough? | house and visible walls |
|---|---|---|---|
| MF (matrices, operator norm) | yes | **yes** | enough |
| surjunctive | yes | yes (`graph-folds-over-surjunctive-groups-are-surjunctive`) | enough |
| all subgroups have Hughes-free division rings | yes | yes (`vertex-injective-quotients-give-hughes-free-division-rings`) | enough |
| residually finite | yes | no: Higman's double of `BS(1,2)` | enough |
| hyperlinear (matrices, normalized trace) | yes | no: a double of Kun and Thom, by work of Liu and Thom | enough |
| sofic (permutations) | yes | no: a double of Kun and Thom | enough |

"House needed" is trivial in every row: if the glued group has the property, it is itself a house. The house is
always taken in the class of the row. The first row is `mf-graphs-of-groups-are-those-with-an-mf-house`, the last
column is `separable-walls-carry-imitation-in-graphs-of-groups`.

So for MF there is one condition, and it is exact. **The glued group is MF if and only if the rooms fit into one
MF house.** Whether the walls are visible does not matter, and closed walks through the picture do not matter.

## Two sharp pairs

**Same rooms, same wall, another glue.** There are a locally residually finite group `K` and an automorphism `phi`
of `K` such that `K x| Z` is not MF (`lef-normal-amalgams-need-not-be-mf`). Take two copies of the room
`K wr Z/2`, and the wall `K x K` of index two in both.

- Glue by the identity: the group is MF. The house is `K wr Z/2`.
- Glue by `(x, y) -> (x, phi(y))`: the group is not MF. So there is no MF house for this door.

Rooms and walls are the same. The rooms are locally residually finite, but not finitely generated, and the wall has
index two. Only the glue differs. (For a finitely generated residually finite `K` this construction gives only
residually finite groups.)

**Same house, another wall.** Take a double `G *_H G` with `G` residually finite. The house is `G`, so the double is
MF for every `H`.

- The double is residually finite if and only if `H` is an intersection of subgroups of finite index. (If the double
  is residually finite, compare its two copies of `G` in finite quotients: they agree exactly on `H`.)
- If `H` in `G` is a pair of Kun and Thom, the double is not sofic, and for `q = 2` not hyperlinear.

## How to check a picture

- **All doors are identities or conjugations inside one group `A`.** `A` is a house. This covers doubles, and HNN
  extensions of `A` in which the letter acts on a subgroup like an element of `A`, even if that element pushes the
  subgroup into a proper part of itself.
- **A finite tree in which every wall is a retract of both rooms.** The product of the rooms is a house. Graph products are
  built in this way, one vertex at a time, so graph products of MF groups are MF
  (`graph-products-of-mf-groups-are-mf` has a proof with explicit sizes).
- **Finitely many finite rooms.** A finite symmetric group is a house, and all walls are visible. This is classical.
- **A quick test for walls.** If some element of the house conjugates a wall to a proper part of itself, the wall is
  not visible.

## Why MF does not see the walls

Imitation in the operator norm has to move one vector for each element. Hyperlinear and sofic imitation has to move
almost everything. An element that forgets the wall can be made to act on very few coordinates. The norm sees this,
and the normalized trace does not. This is the idea and not a proof.

## Open problems

1. Let `N` be a free normal subgroup of `G` with `G/N` MF. Is `G` MF? Yes, if `G` acts on a tree on which `N` acts
   freely, by the theorem. Yes, if `N` is finitely generated of rank at least 2: then `G` embeds in `Aut(N) x G/N`,
   and `Aut(N)` is residually finite. We do not know the answer for infinite rank, or for rank one.
2. The proof for MF uses a theorem on C*-algebras. Find explicit matrices for a double of an MF group, and bound
   their size. For residually finite groups there is such a proof
   (`free-generalized-wreath-over-residually-finite-group-is-mf`).
3. Which other properties of groups need only the house? The table has three that do and three that do not. Is there
   a reason that one can read off from the definition of the property?

## Who can use it

People who look for groups that are not MF: a graph of groups is a candidate only if its rooms fit into no MF house.
Once there is an MF house, no choice of walls inside it gives a group that is not MF. People who prove that a group is MF, for example a lattice in a product of
trees: one homomorphism to an MF group that is injective on the vertex groups is enough.

## What is known, and what we did not check

- Shulman (arXiv:2603.13564, preprint) proved that `A *_C A` is MF for every separable MF C*-algebra `A`, gave the exact
  criterion for amalgams of C*-algebras, and treated central HNN extensions of C*-algebras. The first row of the table
  rests on this work. The step from C*-algebras to all MF groups is a short extra argument
  (`mf-symmetric-double-invariance-proof`). What we add is the passage to all graphs of groups, and the statement as an
  equivalence for groups.
- The visible-wall column for residually finite, hyperlinear and sofic groups is mostly known. For finite graphs it
  follows from Corollary 6.5 of Merladet Uriguen and Minasyan (arXiv:2505.18054), who prove the same form for the property
  (VRC). Gao, Kunnawalkam Elayavalli and Mj (arXiv:2408.11724) treat sofic groups with a weaker condition on the wall. We
  give one short proof for the three properties.
- For sofic groups, visible walls can be replaced by the weaker condition that the coset actions are sofic (Gao,
  Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945; `free-kernel-tree-actions-embed-in-free-generalized-wreath`).
  They treat hyperlinear groups in the same way.
- We searched our own graph and the web on 2026-12-16 and found no statement of the equivalence for graphs with loops.
  We did not check the papers that cite Shulman.
- The examples of Kun and Thom, and for hyperlinearity the work of Liu and Thom, are cited, not proved here.
