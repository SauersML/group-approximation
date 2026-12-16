# Views from far away

**The question.** Look at an infinite group from very far away. How much of what you see is the group, and how much is the
ruler you brought along?

![Left: the integers with steps 2 and 3 as a road with three lanes, a road block of three numbers and a sphere of six. Right: four views of the plane, a diamond, a square, a hexagon and a long flat diamond](views-from-far-away.svg)

**The picture.** A group becomes a landscape when you choose a finite list of steps (generators): the distance from the start
to an element is the smallest number of steps that lead there. Another list gives other distances. We say that two lists give
*the same view* if far away all distances agree up to one constant factor, that is, up to the choice of a unit.

On the left is a group with two ends, a road. Whatever steps you choose, the view is the same. On the right is the plane. Its
view is a polygon, and every new long step can add a corner. So there are infinitely many views.

## Three theorems

1. **One view or infinitely many** ([statement](../../research/one-view-from-far-away-or-infinitely-many.md),
   [proof](../../research/one-view-from-far-away-or-infinitely-many-proof.md)). An infinite, finitely generated group of
   matrices over a field has exactly one view if it has two ends, and infinitely many otherwise. The same is true for
   hyperbolic groups and for solvable groups.
2. **Lanes** ([statement](../../research/lanes-of-a-two-ended-group-are-half-a-sphere.md),
   [proof](../../research/lanes-of-a-two-ended-group-are-half-a-sphere-proof.md)). For a group with two ends three numbers are
   equal: the largest number of disjoint two-way infinite paths, the smallest road block, and half the size of every
   large sphere. This number times the distance is the same for all lists of steps, up to a bounded error. So twice as many lanes
   make every long way half as long.
3. **Never two, never seven** ([statement](../../research/every-group-has-one-view-or-infinitely-many.md),
   [proof](../../research/every-group-has-one-view-or-infinitely-many-proof.md)). Every infinite, finitely generated group has
   one view or infinitely many. If a group of exponential growth has only one view, then every shortest path in it that is
   long enough for `n` is as rich as the group itself: for each `n`, on the exponential scale, its pieces of length `n` give as many different elements
   as there are within `n` steps.

![Five views of the plane. The price of a diagonal step falls from 2 to 1, and the diamond turns into an octagon and then into a square](views-can-be-mixed.svg)

**Why there is nothing between one and infinity.** Two rulers can be mixed. Let every step of the first list cost 1 and every
step of the second cost `s`, and let `s` slide. The mixture changes continuously from one view to the other, and lists of steps
come as close as we like to every mixture.

**Why a group of matrices without two ends has infinitely many.** Add one very long step in one direction. If the view did not
change, then *all* distances would have to shrink by about the same large factor. In a group of exponential growth this is impossible, because there are not enough short
words for so many elements. In a group of polynomial growth the long step can be seen as a sharp corner of the view.

## What survives

| Group | Views | What the view shows |
|---|---|---|
| Two ends | one | a line; the only number left is the count of lanes, which sets the unit |
| The grid `Z^d`, `d >= 2` | infinitely many | a convex body with rational corners, symmetric about its centre; every such body occurs |
| Nilpotent subgroup of finite index, not two ends | infinitely many | at least a norm on the largest torsion-free abelian quotient of that subgroup |
| Exponential growth and an element whose powers move away at a steady speed | infinitely many | adding the powers of this element one at a time gives infinitely many views |

## An open question

Is there an infinite, finitely generated group without two ends that has only one view? By the first theorem it is not a group
of matrices, and by the third it is not a direct product of two infinite groups. The powers of its elements never move away at a steady speed, or its growth is not
exponential. Infinite groups in which every element has finite order are the first place to look.

**Known before.** Each of the three pages says what we searched and what we found (16 December 2026).
