# How many 2-cells must break before a group looks like a tree?

Two pages by op-twodim, 16 December 2026. Every statement marked with a page name is proved there, and each of these proofs has been read by one fresh reader.

**In one sentence.** The *cost* of a group counts the edges that are needed to join the points of an orbit, and it is at least `1 + b_1^(2) - b_0^(2)`; the *tree defect* counts the 2-cells that are left when the edges have been bent into a tree as well as possible, and it is at least `b_2^(2)`. So it is a kind of cost, one dimension higher. One difference: its value depends on the presentation, but whether it is zero does not.

## The picture

Draw the Cayley complex of a finitely presented group: points, edges for the generators, and a 2-cell for every relator at every point. You may replace each edge by a detour, another path with the same two ends. You may do this at random, as long as the
rule looks the same from every point of the group. After that, follow the boundary of a 2-cell along the detours. In a tree every closed path runs back along itself. So call a 2-cell *saved* if its new boundary does this, and *broken* if not.

**The tree defect `td` is the smallest possible number of broken 2-cells per point.** It is zero if almost all 2-cells can be saved.

![Left: the plane with a detour. Right: the four squares of a product of two free groups.](how-many-2-cells-must-break.svg)

Examples. In the plane (the group `Z^2`) all squares can be saved except a share as small as you like: push every horizontal edge up to the next marked line, and mark few lines. In the product of two free groups of rank two there are four squares at each point. Three can be saved, and the fourth cannot.

## Why one should care

- **Defect zero gives finite models.** If `td = 0`, the group is sofic. This is how J. Son proved in October 2026 that all one-relator groups are sofic, building on A. Poulin and K. Wrobel.
- **It is an invariant that sees more than L2-homology.** It is at least the second L2-Betti number, and it can be larger.
- **It measures the distance to the treeable groups.** All 2-cells can be saved exactly if the group is treeable.

## What is proved

1. *Lower bound.* `td >= b_2^(2)`, with equality for right-angled Artin groups of graphs without triangles (`broken-2-cells-at-least-second-l2-betti-number`).
2. *Cost.* The broken 2-cells also pay for the gap between the cost and the first L2-Betti number: `td >= b_2^(2) + (cost - 1 - b_1^(2) + b_0^(2))` (`few-broken-2-cells-make-a-group-cheap`). So `td = 0` answers Gaboriau's question on cost for the group.
3. *Upper bound by pivots.* If the relators have leading edges in an order, with different generators, all their 2-cells can be saved at once (`leading-edges-save-2-cells`). This contains one relator, reducible presentations, mapping tori and trees of commuting generators.
4. *Coherence.* For virtually RFRS groups of dimension at most two, `td = 0` means the same as coherent (`coherent-rfrs-2-groups-are-approximately-treeable`; the main part is a theorem of S. Fisher and P. Sanchez-Peralta).
5. *Hyperbolic examples with an exact positive value* (`mapping-torus-presentations-have-sharp-tree-defect`).
6. *Extensions.* If `N` is an amenable normal subgroup and `G/N` has defect zero, then `G` has defect zero, so it is sofic (`amenable-kernels-keep-tree-defect-zero`). For sofic quotients in general this fails: Kun and Thom have groups that are not sofic, with abelian kernel and residually finite quotient. So defect zero
   is a stronger kind of soficity that survives such extensions. It is weaker than being close to a tree in the usual sense: the semidirect product of `Z^2` with `SL_2(Z)` has defect zero and is not approximately treeable (`defect-zero-does-not-imply-approximately-treeable`).
7. *Limits.* For infinite groups with property (T) the defect is positive, also when all L2-Betti numbers vanish, as for `SL_3(Z)` (`kazhdan-groups-have-positive-tree-defect`).

8. *How long must the detours be?* Let almost nothing break, only a share `e` of the 2-cells. Then the mean length of the detours stays bounded only for virtually free groups. It is of order `log(1/e)` for `Z^d` and for surface groups, and of order `1/e` for a free group times `Z` (`detours-to-a-tree-have-logarithmic-length`,
   `commuting-directions-force-long-detours`). So there is a second number behind the first one: how much one has to pay to look like a tree.

## Open problems

1. **Dimension two.** Is `td = b_2^(2)` for every finite aspherical 2-complex? If yes, all groups with such a complex and `b_2^(2) = 0` are sofic, and Gaboriau's question on cost has the answer yes for all these groups. A smaller step: a group with a finite
   aspherical 2-complex, `b_2^(2) = 0`, and no presentation with pivots (`tree-defect-equals-second-l2-betti-in-dimension-two`).
2. **A number for `SL_3(Z)`.** The proof for property (T) gives a positive bound but no useful value. How large is `td` for a standard presentation?
3. **Which quotients are safe?** Let `Q` be a group such that every group with amenable kernel and quotient `Q` is sofic. Does `Q` have defect zero? The first case that we cannot decide is the product of two free groups of rank two: it has defect 1 in the standard presentation, and we do not know
   if all groups with amenable kernel and this quotient are sofic.

4. **Which lengths occur?** Is there a group with defect zero that is not virtually free and needs detours shorter than `log(1/e)`? Is there one that needs more than every power of `1/e`? What is the answer for the semidirect product of `Z^2` with `SL_2(Z)`?

## Who else could use it

People who compute cost and L2-Betti numbers (an upper and a lower bound in one picture); people who study coherence and nonpositive immersions (a statement about one complex instead of all subgroups); people who look for groups without finite models (they need `td > 0`, so this says where not to look).

## What was known before

Cost and its bound by the first L2-Betti number (Levitt, Gaboriau); its connection with the growth of the number of generators (Abert--Nikolov); higher-dimensional variants of Elek's invariant `beta` for sequences of graphs, defined by the homology of Rips complexes (Carderi--Gaboriau--de la Salle, arXiv:1812.00704v3). We found no count of 2-cells like the one here. Treeable and almost treeable groups (Adams, Pemantle--Peres, Lyons, Gaboriau; Goldbring--Seward--Tucker-Drob); that almost treeable groups have `b_n^(2) = 0` for `n >= 2` (Gaboriau); that infinite groups with property (T) are not treeable (Adams--Spatzier); the cutting method (Poulin--Wrobel) and its use for
soficity (Son); that only virtually free groups have integrable embeddings into free groups (Bowen); that nonamenable products are not treeable (Pemantle--Peres). The number `td` itself, and statements 1 to 3 and 5 to 8 in this form, we did not find in print (searches of 16 December 2026, not exhaustive).

A caution: `td` depends on the presentation. Whether it is zero depends only on the group.
