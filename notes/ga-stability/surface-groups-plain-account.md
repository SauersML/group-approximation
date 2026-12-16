# Surface groups are flexibly Hilbert-Schmidt stable: a plain account

## The question

Take a space with d complex coordinates (d may be huge). A *unitary matrix* is a linear map that preserves lengths; think of a rotation. The *commutator* `[A,B] = A B A^-1 B^-1` equals the identity 1 exactly when A and B commute. Suppose that g >= 2 pairs of unitary matrices almost satisfy one equation:

`[A_1,B_1][A_2,B_2]...[A_g,B_g] = 1`.

Is there an exact solution nearby? Exact solutions are the *representations* of a *surface group*, the group of loops, up to deformation, on a closed surface with g holes.

Distance here is *Hilbert-Schmidt distance*, a root-mean-square error over all directions. If d is large, a few directions can be badly wrong while this average is tiny.

[The theorem](../../research/surface-groups-are-flexibly-hs-stable.md) says: for every tolerance e > 0 there is a D > 0, the same for all d, such that if the product is within D of 1, there is an exact solution in some dimension between d and (1+e)d whose d-by-d corner is within e of the given matrices. *Flexible* refers to this small extra room. *Strict* stability, with no extra room, is not proved.

## Two ideas

A list of matrices has a *spectral gap* if every matrix that nearly commutes with all of them is close to a multiple of 1. So no part of the space, however small, is almost cut off from the rest. The gap is a number k; larger means better mixed. There are two ideas. (a) If the gap is missing, glue on a small, very well mixed exact solution in a direction that the equation cannot see. The equation is not disturbed, and the whole list gets a gap. (b) With a gap, repeat correction steps. After j rounds the error is at most about 10^(-a 3^j), while the gap is still at least about 10^(-b 2^j). Since 3^j outgrows 2^j, the error wins if it starts small enough.

The gap sets the price of a correction: to cancel an error of size r, it is enough to move the matrices by about r/k^2.

## The steps

**1. Assume the theorem fails, and pass to a limit.** Then there are bad examples whose errors tend to 0 and whose dimensions grow without bound. We need this because the equation holds exactly in the limit. A standard construction, the *ultraproduct*, turns the sequence into one infinite-dimensional system.

**2. Split off the small blocks.** Part of the limit may break into blocks of size at most a fixed number E. They must go because step 3 needs a very small piece of each block, and in a block of size 5 every nonzero piece is at least one fifth. This part is solved directly: finitely many exact solutions of size at most E approximate all others.

**3. Choose where to glue.** We need a small share of the directions such that the *projection* onto them (keep these, erase the rest) commutes with B_1 and every matrix nearly commuting with the whole list is visible there. Otherwise a cut-off part could stay cut off after gluing. In the limit a suitable piece exists, because the small blocks are gone. [A selection lemma](../../research/diagonal-projection-catches-almost-central-operators.md) carries this back to finite matrices, picking a few of the coordinates in which B_1 is diagonal. Its main tool is [a theorem of Marcus, Spielman and Srivastava](../../research/mss-isotropic-vector-partition.md): short vectors that are balanced over all directions split into two groups, each almost half as strong in every direction. Repeated halving leaves few coordinates that still see enough, with constants independent of d.

**4. Glue.** [This step](../../research/surface-relator-gap-attachment.md) creates the gap that every correction needs. It works because A_1 occurs only inside `[A_1,B_1]`. If R commutes with B_1, then

`(A_1 R) B_1 (A_1 R)^-1 B_1^-1 = [A_1,B_1]`,

so the equation cannot see R. We place a small exact solution with a gap beside the given matrices, as a new block. R is a 45-degree rotation between the chosen directions and equally many new ones. The new block contains a copy of the matching part of B_1, so R commutes with the enlarged B_1. The mixing comes from [pairs of well mixed matrices](../../research/quantum-expander-pairs-in-every-dimension.md), which exist in every size.

**5. Correct, in rounds.** [These rounds](../../research/surface-relator-gap-gives-nearby-representation.md) turn "almost" into "exactly". Each has three parts.

- *Surgery.* The correction needs the error to be small in every direction, not only on average. [Surgery](../../research/surface-relator-small-rank-surgery.md) achieves this by changing the matrices on few directions and adding a small block. It works because the bad directions are few, and a second pair of matrices (g >= 2) can cancel what is left in the new block. It also removes an obstacle. The angles by which the product turns its eigenvectors add up to a whole number of full turns. Small corrections cannot change this number; surgery makes it zero.
- *Gap repair.* The new block may spoil the gap, so we glue again. This works because the old gap still controls all but a few directions.
- *Newton step.* [This step](../../research/surface-relator-newton-step.md) shrinks the average error by solving the equation as if it were linear, 74 times in a row. It works because each matrix occurs exactly twice, once as itself and once inverted. So the correction is computed by averaging, like spreading heat, which never increases the largest error.

In one round the error is cubed, while the gap is roughly squared. Leaving out constants, the error may go 10^-1, 10^-3, 10^-9 while the gap goes 10^-1, 10^-2, 10^-4. The error must stay below a fixed high power of the gap, and a small enough starting error ensures this.

The room allowed for gluing halves each round, like 1/2, 1/4, 1/8, so the total stays small. Dimensions are whole numbers that never decrease and stay bounded, so eventually they stop changing. From then on the matrices converge, and their limit is an exact solution.

**6. Put the parts together.** The solutions from steps 2 and 5, side by side, form an exact solution near a supposed bad example, a contradiction.

## What the theorem does not say

- It does not give strict stability.
- It gives no rate: the proof by contradiction does not show how small D must be.
- It says nothing new about *soficity* (roughly, whether a group can be approximated by finite permutations). Surface groups were already known to be sofic.
- The proof was checked only by AI reviewing agents inside the project and by the team lead, also an AI. No outside expert has checked it, and it is not formalised (verified by a proof-checking program).

## Credit

Becker and Lubotzky [asked](https://arxiv.org/abs/1809.00632) whether surface groups are P-stable (for permutations) or HS-stable (for unitary matrices). That question is about strict stability and, as far as we know, is open. Lazarovich, Levit and Minsky [proved](https://arxiv.org/abs/1901.07182) the flexible version for permutations. Fournier-Facio and Willett [proved](https://arxiv.org/abs/2603.18456) very flexible stability for unitary matrices, where the extra room is not controlled.

The [theorem of Marcus, Spielman and Srivastava](https://arxiv.org/abs/1306.3969) is an ingredient of step 3, and [Hastings's theorem](https://arxiv.org/abs/0706.0556) of step 4. Gao, Ioana and Vigdorovich [used](https://arxiv.org/abs/2605.02242) the commutator identity of step 4 earlier, to create spectral gaps in infinite dimensions.
