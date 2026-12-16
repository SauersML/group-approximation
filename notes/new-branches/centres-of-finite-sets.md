# Groups in which every finite set has a centre

**The question.** In the plane every finite set of points has a centre, for example the middle of the smallest upright box
around it. If the points move a little, so does the centre. In which infinite groups is there anything like this?

"A little" means: if two sets are at distance `t` from each other, their centres are at distance at most `K t + K`, with one
number `K` for all sets, small or huge. The centre need not lie in the set, and it need not respect the multiplication.

![Left: a closed path in the plane, one piece of it with the smallest upright box around it and the middle of the box. Right: the middles for all pieces of all lengths form a net that fills the closed path and ends in one point](centres-sweep-out-a-disc.svg)

**The picture.** Take a closed path in a group with centres. For each point of the path take the piece of the path around it, and
the centre of this piece. Let the pieces grow. At first the centres run along the path. In the end every piece is the whole path,
and all centres are the same point. On the way they have swept out a disc. A path with `n` steps needs about `n^2/2` small squares.
So in a group with centres every closed path can be filled, and quadratic area is always enough.

## The theorem

([statement](../../research/groups-in-which-every-finite-set-has-a-centre.md),
[proof](../../research/groups-in-which-every-finite-set-has-a-centre-proof.md))

1. **Centres complete maps.** A group has centres exactly if every map into it that is given only on a part of a space, and does
   not stretch distances, can be completed to the whole space with bounded stretching.
2. **It is a property of the large-scale shape.** It does not depend on the generators, and it passes to products, to subgroups and
   overgroups of finite index, and to retracts.
3. **Centres fill holes.** Such a group is finitely presented, closed paths of length `n` bound discs of area at most about `n^2`,
   holes of every higher dimension can be filled as well, and seen from infinitely far away the group is contractible.
4. **Nilpotent groups** have centres only if they are abelian up to finite index.

| With centres | Without centres |
|---|---|
| free groups and all hyperbolic groups | `BS(m,n)` with `m`, `n` nonzero and `\|m\| != \|n\|` |
| abelian groups | the Heisenberg groups |
| mapping class groups of surfaces of finite type | `Aut(F_n)` and `Out(F_n)` for `n >= 3` |
| cocompact lattices in semisimple Lie groups with finite centre | `SL_n(Z)` for `n >= 3`, and non-cocompact lattices in `SU(n,1)` for `n >= 2` |
| groups of finite-dimensional CAT(0) cube complexes (proper, cocompact action) | |

The table combines the theorem with known results of others, which the proof names.

**Why it works.** *A set is a function.* Describe a set by the distance of every point of the group from it. Close sets give close
functions. So a rule for centres is the same as a way to push the space of all such functions back onto the group. *A missing value is a
centre.* Suppose that a map is not yet given at `y`. Collect the values at the given points near `y`, with a ball around each value
that gets smaller when the given point is farther from `y`. The union of these balls changes slowly with `y`. Its centre is the
missing value.

**Why the Heisenberg groups fail.** From infinitely far away the integer Heisenberg group is a space with three coordinates in
which the volume grows like the fourth power. If it had centres, one could replace a piece of it by finitely many flat simplices and
push them back. Flat simplices of dimension three stay of dimension at most three, but they would have to cover a piece of
dimension four.

**What it is good for.** To show that a group has no centres, one hole that is too expensive is enough, in any dimension. And if a
group has centres, so has every retract of it. So a single bad retract, for example a Heisenberg group at a cusp, spoils the whole
group.

## Two questions

1. Does every group that acts properly and cocompactly on a CAT(0) space have centres?
2. If a group has centres, can they be chosen so that they move along with the group, `c(gA)` close to `g c(A)`? For hyperbolic
   groups, mapping class groups and abelian groups (also up to finite index) they can. Wherever they can, the group has only
   finitely many finite subgroups up to conjugation.

**Known before.** With the best constant, 1, these are the coarsely injective groups, and for them most of part 3 and part 4 are known.
For mapping class groups Durham, Minsky and Sisto constructed centres for sets of at most `k` points, for every `k`.
The page of the theorem says what we searched and what we found (16 December 2026). One AI reader has checked the proof, no human expert
has.
