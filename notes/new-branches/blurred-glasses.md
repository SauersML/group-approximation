# What can you see of a group from far away?

Two groups *look the same from far away* if all their distances agree up to a fixed factor and a fixed error.
Usually very different groups look the same. What can still be seen? For instance: can one see whether finite things can imitate the group?

![Left: the same network of steps twice, once for a group that finite networks can imitate and once for one that they cannot. Right: three round countries P, k1P, k2P that all overlap one country Q](blurred-glasses.svg)

## Two answers

**Often not even that.** Two groups can have exactly the same network of steps, and finite networks can imitate only one of them
([page](../../research/soficity-not-visible-in-unlabelled-cayley-graphs.md), given a [preprint of Thom](https://arxiv.org/abs/2612.24298)).

**But every group can be made visible.** *For every finitely generated group `K` there is a finitely generated group `G` such that every
finitely generated group that looks like `G` from far away contains `K`*
([theorem](../../research/every-fg-group-can-be-forced-into-a-qi-class.md)).

There is even one finitely presented group `G` such that everybody who looks like it contains *every* finitely presented group.

So there are three kinds of landscapes. "Can be imitated" means *sofic* here: there are finite sets of points on which the group almost acts by permutations.

| Groups that look like it from far away | Example |
|---|---|
| all can be imitated | the grid `Z^d`, free groups, every amenable group |
| some can and some cannot | `Sp(10,Z) x Z/3`, given Thom's preprint |
| none can | the finitely presented group `G` above; also a [hyperbolic group](../../research/qi-classes-with-no-group-that-can-be-imitated.md), given a [preprint of Sandhu and Thom](https://arxiv.org/abs/2610.24836) |

## Why it is often invisible

Take a group with a finite normal subgroup `N`. Choose as steps all elements that lie over the steps of the quotient. Then the
network of steps only knows the quotient and the size of `N`. It does not know how the two are glued.

**Matrices with small mistakes.** The same happens for imitation by finite matrices whose mistakes are small in the operator norm (*MF groups*), and here no preprint is needed
([page](../../research/mf-not-visible-in-unlabelled-cayley-graphs.md)). Take a group `V`, a subgroup `P`, and hang a cluster of 16 points on every coset of `P`.
In one group, walking with `P` leaves the 16 points where they are. In the other it turns them. The network is the same, because a turn only changes the names of the points.
Both groups can be imitated by permutations. But matrices see the turn: the smaller group `tPt^-1` fixes something that `P` moves. In a matrix algebra `P` and `tPt^-1` have equally many
fixed vectors, because `t` carries one to the other. So what one fixes the other fixes too. (With small mistakes this still works, because `P` is a very rigid
group: it has Kazhdan's property (T).) So the group with the turn cannot be imitated in this way. The group without the turn can.

Finite subgroups are not the only reason. There are two groups without elements of finite order and a one-to-one
correspondence between them that changes distances only by a bounded factor, and only one of them is sofic
([page](../../research/torsion-free-bilipschitz-pair-only-one-sofic.md), given Thom's preprint).

## How to make a group visible

**First, build a landscape in which nothing can move** ([theorem](../../research/every-fg-group-embeds-in-a-qi-rigid-group.md)).

1. *Countries.* Take the quaternionic hyperbolic plane. By a theorem of Pansu every map of it that is right up to a fixed distortion
   is close to a perfect symmetry. A lattice `P` in it is a country.
2. *Moves.* The generators `k_1, k_2, ...` of `K` move `P` to other countries `k_1 P, k_2 P, ...`.
3. *Hands.* One more country `Q` overlaps `P` and all the `k_i P`. The overlaps are thin, but they point in all directions.
4. *Nothing can move.* A map with bounded distortion takes countries to countries, because a country is too thick to be cut by the thin
   overlaps. If one country stays still, its overlap with the next one stays still, and then the next one does. So the whole
   landscape has only the symmetries of the group itself, up to finitely many.

Everybody who looks like this group is this group, up to finite index and finite kernels.

**Second, protect `K` from both.** Finite index cannot hurt a group that has no finite quotients, so we first put `K` into such a group.
Finite kernels cannot hurt `K` if `K` can always be lifted. For this we use two extra letters: `s` moves `K` to a second copy that commutes with
`K`, and `d` moves `K` to the diagonal of the two. So each `g` in `K` is a quotient of two of its own copies, `g = g^d / g^s`. Now lift `g`
in any way and take the quotient of the two lifted copies. A wrong choice of the lift cancels. So `K` has a lift that needs no choice.
(To get a homomorphism, one adds two such letters twice.)

## Hyperbolic groups and Gromov's question

The group `G` above is large: it contains two commuting copies of `K`. If `K` is hyperbolic, can `G` be hyperbolic too? This turns out to be an old question in new clothes.
Gromov asked whether every hyperbolic group is residually finite, that is, whether each of its elements can be seen in some finite quotient.
*Take a one-ended torsion-free hyperbolic group `K`. Then some hyperbolic group forces `K` on everybody who looks like it if and only if
some hyperbolic group is not residually finite.* The same is true if one speaks only of torsion-free groups ([theorem](../../research/hyperbolic-groups-can-be-forced-by-hyperbolic-groups.md)).

- If all of them were residually finite, one could always find a subgroup of finite index that avoids `K`. It looks the same from far away.
- Since September 2026 one knows a torsion-free hyperbolic group that is not residually finite. So every torsion-free hyperbolic group `K` can be made visible by a
  hyperbolic group.

## Blurred glasses

Let us give the finite networks the same glasses. Call a group *coarsely sofic* if there are finite networks whose surroundings, at
almost all places and up to any radius, look like the group up to *one fixed distortion*
([definition and theorem](../../research/blurred-finite-models-of-rigid-groups-are-exact.md)). This can be seen from far away by its very definition.

- Every group that looks like a sofic group is coarsely sofic, also if it is not sofic itself.
- If nothing can move in the landscape, then blurred models are as good as exact ones: the group is coarsely sofic exactly if it is sofic.
- So some infinite landscape is resembled by no finite network, not even through blurred glasses. Whatever distortion one allows,
  there are a radius and a share, and in every finite network with a bounded number of neighbours more than this share of the places look wrong.

*The idea.* At each good place of the network we have a blurred map of the landscape. Two maps of the same region differ
by a symmetry of the landscape, and these symmetries form a discrete set. So the *changes* of maps are exact although the maps are
blurred. The points on all maps, glued along these changes, form a finite set, and the group acts on it with few mistakes.

## Who can use it

- *Geometry of groups:* for every property that passes to subgroups and fails for some finitely generated group, there is a landscape in which no
  group has it. No separate construction is needed for each property.
- *Graph theory:* networks with a prescribed local picture need not exist even if the picture may be distorted.

## Open problems

1. Is every coarsely sofic group quasi-isometric to a sofic group?
2. Is Brin's group `2V` coarsely sofic?
3. Two groups that look the same from far away: can only one of them be hyperlinear (imitated by matrices with mistakes that are small on average)?
   Thom's preprint announces work of A. Dogon that would give a pair.
4. Are there two torsion-free groups with the same network of steps, only one of them sofic?
5. Are there two *hyperbolic* groups that look the same, only one of them sofic?
6. Can a hyperbolic group `K` *with* elements of finite order be forced into all groups that look like some hyperbolic group?

**Where our methods stop.** Problem 3: our proof for MF groups compares dimensions, and this needs mistakes that are small everywhere, not only on average
([what we tried](../../research/hyperlinearity-not-visible-in-unlabelled-cayley-graphs.md)). Problem 4: our bounded correspondence rounds a height down to a whole number, and this changes the network.

**Status.** The proofs were written by one AI agent, and each was read once by another one. No human expert has read them, and no proof assistant has checked them. What was known
before, and what we searched on 16 December 2026, is on the pages. No priority is claimed.
