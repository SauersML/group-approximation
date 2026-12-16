# Networks from finite pieces that mix as fast as any can

**In one line.** Glue copies of a few finite symmetric pieces at random. Then, for any finite list of walking rules, a large network of this kind with high probability mixes almost as fast as any large network from these pieces can. But networks that are as good as possible for one rule can fail completely for another one.

This page is for a reader from outside. It says what the theorem on [random free actions](../research/free-actions-of-free-products-strongly-converge.md) buys, draws one example, and answers one question.

![Three panels. First: the two pieces, a triangle in which one can turn and an edge which one can cross. Second: the smallest coloured network, 6 places, an orange triangle inside a blue one, joined by three edges; a dashed path crosses an edge from orange to blue, turns, and crosses back to orange. Third: dots for networks with 600 places. For rule A the ring is at almost 1, and the random networks and the random coloured ones are near 0.988, the best value for very large networks. For rule B the random networks are near the best value 0.957, but the ring and the coloured networks are at 1](networks-from-finite-pieces.svg)

## What it buys

Take a few finite groups `G_1, ..., G_m`, each with at least two elements, at least two of them, and not just two groups of order 2. A *piece* of kind `i` is a set of `|G_i|` places on which `G_i` acts as on itself, so it looks the same from each of its places. A *network* is a finite set of places in which each place lies in exactly one piece of each kind. A *rule* tells a walker how to make one step: a finite list of instructions like "turn in your piece of kind 1, then in your piece of kind 2", with fixed chances, the same at each place, and each instruction is as likely as its reverse. The *tone* of the rule on a network is a number between 0 and 1. In each step the unevenness of a crowd of walkers (root mean square) is multiplied by at most this number, and for the worst crowd by exactly this number. Tone 1: some crowd never gets even.

**The theorem says:** glue the pieces at random. For each finite list of rules, if the network is large, then with high probability the tone of each rule is as near as you like to a certain number. This number is the tone of the same rule on the infinite network in which the pieces are glued without closed ways, except inside the pieces. And no large network from the same pieces can have a tone clearly below it. One can ask for a symmetry in addition: for each finite group `K` there are such networks on which `K` acts freely, commuting with all instructions, and still all tones are right in the limit ("Addition" in the [claim](../research/finitely-many-good-norms-can-hide-a-small-network.md)).

**It does not say** how large the network has to be, and it gives no recipe without chance. Much of it was known before: for triangles and edges it is a theorem of Y. Shen and Y. Wu, and for all finite groups it rests on a theorem of M. Barbieri and U. Jezernik, whose proof we did not check. Our step is only that each piece can be complete.

**Large pieces.** The pieces may also grow with the network, up to one ring or one sheet of squared paper with all places: see [Two slow networks glued at random make a fast one](rings-and-sheets.md).

## An example to draw: triangles and edges

The groups are `Z/3` and `Z/2`: each place lies in one triangle, in which one can turn left or right, and on one edge, which one can cross. The number of places is divisible by 2 and by 3. The picture shows a network with 6 places, the smallest possible number.

**Rule A.** Go to one of your three neighbours, each with chance 1/3. The best value for very large networks is

    (1 + sqrt(13 + 8 sqrt 2)) / 6  =  0.9885.

(A small network can be better: the one with 6 places has tone 2/3.) Here are networks with 200 triangles and 300 edges, so with 600 places.

| how the triangles are glued | tone of rule A | steps until the slowest unevenness has shrunk to 1/e = 0.37 |
|---|---|---|
| two circles of 100 triangles, joined like a ladder ("ring") | 0.99974 | 3800 |
| at random, 5 tries | 0.9871 to 0.9909 | 77 to 109 |
| best for very large networks | 0.9885 | 86 |

The pieces are the same, only the gluing is different.

*To check it by hand.* Shrink each triangle to a point. This gives a graph with three edges at each point. If `c` is an eigenvalue of this graph, then `(1 + sqrt(13 + 4c))/6` and `(1 - sqrt(13 + 4c))/6` are eigenvalues of rule A, and there are no others except 0 and -2/3. So for rule A alone the statement about random networks is in essence J. Friedman's theorem on random graphs with three edges at each point.

## The question: is one good tone enough?

Take larger and larger networks, and suppose that the tone of rule A tends to its best value. Is the same then true for each other rule?

**No.** Colour half of the triangles orange and half of them blue, and glue at random, but only orange places to blue places. Now take another rule.

**Rule B.** With chance 1/2 turn in your triangle, left or right. With chance 1/2 cross your edge, turn there, left or right, and cross back.

The best value of rule B for very large networks is `(1 + 2 sqrt 2)/4 = 0.9571`. But in a coloured network a walker with rule B never leaves their colour: if the crowd starts on orange places, it stays there. The tone is 1. Rule A does not notice anything:

| 600 places, 5 tries each | rule A (best 0.9885) | rule B (best 0.9571) |
|---|---|---|
| glued at random | 0.9871 to 0.9909 | 0.9542 to 0.9660 |
| glued at random, only orange to blue | 0.9854 to 0.9891 | 1 |

(The ring has tone 1 for rule B, too: colour its triangles alternately.)

**Theorem 1.** There are such coloured networks with more and more places for which the tone of rule A tends to the best value. The tone of rule B is 1 on all of them.

**Theorem 2.** The same can happen to each finite list of rules. Fix the list and a small tolerance. Then there are networks from the same pieces, as large as you like, on which each rule of the list has the best tone up to this tolerance, but one other rule has tone 1 on all of them, though its best value is less than 1.

So no finite list of tests with a fixed precision shows that a growing family of networks is good for each rule. (A single finite network is never good for all rules; for this the family must grow.) In the random networks under "What it buys" this does not happen: each rule that you fix comes near its best value.

*Why?* Take one finite network `Y` that is good for the rules of the list. Some ways of walking lead from *each* place of `Y` back to this place, and there are enough of them for a rule whose best value is less than 1. On `Y` this rule does nothing. Now put many places over each place of `Y` and glue them at random, so that the large network has a map to `Y`. The rules of the list do not notice this, because they are good on `Y` already. The other rule sees it forever. In the example one can take for `Y` the network with 6 places in the picture. The two halves of this argument are known; the good one is in Section 5.1.2 of R. van Handel's survey (arXiv:2507.00346). Details are in the [claim](../research/finitely-many-good-norms-can-hide-a-small-network.md) and its [proof](../research/finitely-many-good-norms-can-hide-a-small-network-proof.md). It works for each nonamenable group that is [heard by finite permutations](who-is-heard.md).

**Open for us.** Theorem 2 leaves a small tolerance. Is there a finite list of rules with this property: if in a growing family of networks all their tones tend *exactly* to the best values, then the same is true for each rule? Rule A alone is no such list, by Theorem 1.

## Where it comes from

That no large network is clearly better than the infinite one is the Alon-Boppana bound; the proof page has a short proof for all rules. That the eigenvalues of a small network stay in all networks above it is classical, too. Theorem 1 uses random permutations and a theorem of C. Bordenave and B. Collins (Annals of Mathematics 190, 2019). The random networks: M. Barbieri and U. Jezernik, arXiv:2602.11905, and for triangles and edges Y. Shen and Y. Wu, arXiv:2511.02517. Friedman's theorem is quoted from memory. In two short searches on 16 December 2026 we did not find Theorems 1 and 2 as statements; experts may well know them.

## Who has checked this

The numbers in the tables come from a small program (Lanczos method, random seeds 0 to 4). For the ring it agrees with the exact value up to 0.00001, and for the network with 6 places in the four digits that it prints. One independent AI reader compared the page with the proofs, the numbers and the picture. Its repairs are taken over; the repaired text was not read again. No human expert has checked the page.
