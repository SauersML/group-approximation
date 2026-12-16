# Two slow networks glued at random make a fast one

**In one line.** A long ring is a slow network, and so is a large sheet of squared paper; but glue two of them at random places, and for each fixed walking rule the result is almost as fast as any large network of this kind can be.

![Three panels. First: a ring of 28 places in blue with 14 orange bridges between random places. Second: a blue and an orange sheet of squared paper; dashed lines join places of the upper sheet with random places of the lower sheet, which are the same places of the network. Third: a sheet that is cut into nine small squares of 4 by 4 places; the places at the rim of each square are grey](rings-and-sheets.svg)

This page continues [Networks from finite pieces](networks-from-finite-pieces.md). There the pieces are small, like triangles and edges. Here they are as large as the whole network.

## How fast?

The rule is: stay where you are or go to one of your neighbours, all with the same chance. The *tone* is the factor by which the unevenness of the worst crowd of walkers shrinks in one step. The *steps* tell how long it takes until this unevenness has shrunk to 1/e = 0.37.

| network | tone | steps |
|---|---|---|
| ring of 10,000 places | 0.99999987 | 7,600,000 |
| the same ring with a bridge at each place, to a random partner: 5 tries | 0.9566 to 0.9574 | |
| best for very large networks of this kind | 0.9571 | 22.8 |
| ring of 9,999 places with random triangles: 5 tries | 0.9289 to 0.9299 | |
| best for very large networks of this kind | 0.9295 | 13.7 |
| sheet of 100 by 100 places, opposite sides joined | 0.99921 | 1266 |
| two such sheets, each place of one is a random place of the other: 5 tries | 0.7564 to 0.7577 | |
| best for very large networks of this kind | 0.7581 | 3.6 |

The ring alone needs millions of steps, since a walker must drift around it. With one random bridge at each place 23 steps do the same. (Where to put them if there are only few bridges: [How few bridges are enough?](how-few-bridges.md)) For two sheets it is less than 4. (A network with 10,000 places can be slightly better than the value for very large ones, as one sees in the table. This advantage tends to 0 as the networks grow.)

*For checking.* The first best value is `(1 + 2 sqrt 2)/4`: far from closed ways, a ring with bridges looks like the tree with three edges at each place. With triangles it is `(1 + v)/5`, where `v = 3.64...` is the smallest value of `sqrt(4 + x^2) + (1 - x + sqrt(x^2 - 2x + 9))/2` for `x > 0`. For two sheets it is `(1 + u)/9`, where `u = 5.82...` is the smallest value of `2x - agm(x, sqrt(x^2 - 16))` for `x > 4`; here `agm` is the arithmetic-geometric mean. The last two formulas come from D. Voiculescu's calculus for free sums.

## The theorem

**Theorem.** Take at least two kinds of pieces. Each kind is either a finite group (like the edge and the triangle), or rings, or sheets of squared paper of any dimension with opposite sides joined. Glue them at random, such that each place lies in one piece of each kind. Let the network grow, and let also the shortest ring and the shortest side of all sheets grow, as slowly or as fast as you like, up to one single ring or sheet with all places. Then for each fixed walking rule the tone tends to the best value, in probability. (Two kinds of edges only are excluded.)

*What replaces a walking rule when a piece is large?* Nothing has to: the rule stays the same while the pieces grow. A walker makes short steps in the ring or the sheet and then in another piece. The theorem says nothing about rules that grow with the piece, like "go to a random place of your sheet".

## Why the size of a sheet does no harm

A sheet alone is slow, because a crowd can be spread over it in one long wave. Such a wave does not survive the gluing: in the other sheet its places are scattered at random. To prove this for all crowds at once, cut very large sheets into squares of 100 by 100 places, say, and join the opposite sides of each square. Now all pieces have a fixed size, and the network is one of those on the [first page](networks-from-finite-pieces.md), where the theorem is known. Only places near a cut notice the change. A nasty crowd could sit exactly there. But then move all cuts by one place, and again, and again: there are finitely many positions, and no crowd can sit near the cuts for most of them. So for each crowd there is a position of the cuts for which the cut network describes its next step almost exactly. That is the main idea. The [proof page](../research/rings-and-sheets-glued-at-random-converge-strongly-proof.md) adds that the best value for large squares is close to the one for endless paper, that no smaller limit is possible, and what to do with the places that are left over.

This works since squared paper can be cut into large squares with few places at the rims. Pieces that are themselves like trees cannot be cut in this way, and for them the theorem is false in general: if there are two or more pieces of this kind, a rule that uses only them never leaves a piece and has tone 1, but for tree-like pieces the best value is below 1.

## What was known

V. L. Alev and S. Rao (arXiv:2611.13693, November 2026) study the same gluing for fixed graphs of a large girth. They find the limit in the weak sense and the lower bound, and write: "Although we were unable to show strong convergence results for this model, we will show a weak convergence result when the graphs have increasing girth." Strong convergence is what one needs for tones. For long rings the theorem here shows it. For random orthogonal or unitary gluing in the place of permutations, B. Collins and C. Male have a general theorem (arXiv:1105.4345). For a ring with random bridges and the one rule "go to a neighbour" the result is older, as far as we remember: it follows from J. Friedman's theorem on random graphs. In four short searches on 16 December 2026 we found no statement of the theorem. It rests on the preprint of M. Barbieri and U. Jezernik (arXiv:2602.11905), whose proof we did not check.

Statement with all details: [claim](../research/rings-and-sheets-glued-at-random-converge-strongly.md).

## Who has checked this

The numbers come from a small program (Lanczos method, random seeds 0 to 4). One independent AI reader compared the page with the proof, the numbers and the picture; its repairs are taken over, and the repaired text was not read again. No human expert has checked the page.
