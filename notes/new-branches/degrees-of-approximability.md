# Degrees of approximability

**The question.** A group is *sofic* if finite permutations can imitate it. We now know that some groups are not sofic. So: **if finite things are not enough to imitate a group, what else is needed?**

**What is known and what is new.** The strongest form of the relation studied here is in print: it is the *relative soficity* of Ji, Ogle and Ramsey ([arXiv:1807.07600](https://arxiv.org/abs/1807.07600), withdrawn for an error in a later theorem that we do not use). New here, as far as we found, are the use of the relation to *compare* nonsofic groups, a number that says how well one group imitates another, an obstruction, and the first computed cases.
AI agents proved the theorems, and other AI agents checked them; no human expert has.

## The picture

Turing asked a similar question about computation. Some problems cannot be solved by a machine. So he gave the machine an oracle, a black box that answers one unsolvable problem, and asked what else becomes solvable. This orders the unsolvable problems by strength.

Here the machine is a finite set of points that are permuted. The oracle is a group `H`: every arrow between two points also carries a label in `H`. A loop counts as closed only if the product of its labels is `1`. If a group `G` can be imitated in this way, to any accuracy, then `G` is **below** `H`. With `H` trivial, this is "sofic".

## The definition

`H wr Sym(n)` is the group of all permutations of `n` points with labels in `H`. The distance of two elements is the share of points at which they differ, in the target or in the label. `G` is imitated by `H` **with share `c`** if there are maps `G -> H wr Sym(n)` that are multiplicative up to `eps` on any given finite set and in which every element `g != 1` of it does something at a share at least `c - eps` of the points. The best `c` is `c(G|H)`.

- `G` is **below** `H` if `c(G|H) > 0`.
- `G` is below `H` **in one piece** if `c(G|H) = 1`.

*Why two relations?* For permutations without labels they agree, since a model can be amplified. With labels they can differ: there is a group of which one copy can imitate two copies half of the time and no better. The first relation ignores such multiplicities, the second one counts them.

## Theorems that need no recent result

- **It is an order.** `c(G|K) >= c(G|H) c(H|K)`. So `-log c` is a distance between groups, with a direction. Sofic groups are the lowest degree. A group and its subgroups of finite index have the same degree. For the first relation, `G x H` is the least upper bound of `G` and `H`.
- **The obstruction.** The *sofic radical* `Rad(G)` is the part of `G` that no permutation model can see. The labels must carry it, and there `Rad(H)` must carry it. So every law of `Rad(H)` holds in `Rad(G)`. For a simple nonsofic group this is the whole answer: it is below `H` exactly if `H` contains all finite pieces of its multiplication table.
- **Is there a simplest nonsofic group?** For imitation in one piece, a minimal nonsofic group exists **exactly if**, below some nonsofic group, the smallest finite tables that rule out permutation models stay bounded in size.

## An example with groups that everybody knows

Take the integral symplectic group `Sp(2g,Z)` and its `m`-fold cover, the preimage in the `m`-fold cover of the Lie group. For `m >= 3` finite quotients do not see all of it (Deligne), and for `g >= 5` permutations do not either (Thom, preprint).

**For different odd primes `p` and `q` and `g, h >= 5`, the `p`-fold cover in genus `g` and the `q`-fold cover in genus `h` cannot imitate each other.** In the limit of large genus and for odd `m` and `n`, the `m`-fold cover is below the `n`-fold cover exactly if `m` divides `n`.

So the order is **a web and not a ladder**: every group `H` gives a notion of approximation, "labels in `H`", and many of these notions cannot be compared.

## More computed cases

`W_A` is the lamp group of Kun and Thom with lamps `A`. `D` is a [hyperbolic group](../thin-triangles.md) without sofic quotients (Sandhu and Thom).

| Question | Answer |
|---|---|
| Which lamps can imitate which? | `W_(Z/m)` is below `W_(Z/n)` exactly if `m` divides `n`. All abelian lamps are done. All sets of prime numbers, ordered by inclusion, embed in the order. |
| Are lamps and covers related? | No. A lamp group and a cover as above are never comparable, and the same holds for every nonsofic central extension of a sofic group. |
| Can we make a lamp group simpler? | Keeping only the lamps in the radical does not lower the degree. |
| Do copies count? | `m` copies of `D` imitate `k >= m` copies with share exactly `m/k`. |
| Which numbers are shares? | Every real number from `0` to `1`, already for finitely generated groups. The proof combines infinitely many hyperbolic groups between which there are no homomorphisms. |
| And free products? | `D * D` is below `D` in one piece. But `D^2 * D^2` is not below `D^2`. So the degree of `G` does not determine the degree of `G * G`. All graph products of copies of `D` are computed. |
| Is the radical the only obstacle? | No. For a sofic group `Q` that acts on a countable set `X`, the lamp group `D wr_X Q` is below a sum of copies of `D` exactly if the action is sofic. |
| Is there a greatest degree? | Yes, a finitely presented group has it. But no group with solvable word problem has it. |

**Every number is a best share.** Name any number from 0 to 1, for example 0.7071…: there are two groups `G` and `H`, each generated by finitely many elements, for which the best share `c(G|H)` is exactly this number. So with labels in `H`, and with errors as small as you like, each element `!= 1` of `G` can be made to do something at nearly this share of the points, and no larger share works for all elements. (The points can be different for different elements: in the picture on the left no point sees all five parts.)

![Left: five parts, with room for four of them at each point, so every part is seen at four of five points. Right: the shares 9/10, 4/5, 3/4, 5/7 and so on come as close as we like to 0.7071](every-share.svg)

*Left:* the first group consists of 5 independent copies of one group, and a label has room for 4 of them. *Right:* one group can contain infinitely many such blocks, which cannot help each other. The worst block decides, and the shares of the blocks can approach any number.

The table also separates known [reasons for a group not to be sofic](only-two-reasons.md). Lamp groups fail by rigidity, `D` by counting dimensions, and neither is below the other. Lamp groups and the covers above both fail by rigidity, and they are not comparable either.

These results rest on preprints: [Kun and Thom](https://arxiv.org/abs/2608.06222) for the lamps, [Sandhu and Thom](https://arxiv.org/abs/2610.24836) for `D`, [Thom](https://arxiv.org/abs/2612.24298) for the covers. The greatest degree needs some nonsofic group.

## The space of all groups

The score gives a distance: `d(G, H)` is the larger of `-log c(G|H)` and `-log c(H|G)`. It satisfies the triangle inequality, because scores multiply along a chain of imitations. So the groups become the points of a space ([theorem and proof](../../research/imitation-distance-on-groups.md)).

- **One point is far away.** All sofic groups, so all finite ones, are one single point. Every other group is infinitely far from it.
- **From afar the space contains every landscape.** Take the plane, the hyperbolic plane or any road map. Finitely generated groups can be placed so that all their distances agree with it, up to an error as small as you like.
- **From nearby it is dust.** Take two groups at a positive distance that have no sofic quotients except the trivial one. No curve joins them, and no walk either if its steps are small enough (how small depends on the two groups). The reason: how well a finite table of products can survive takes only finitely many values, so it cannot change slowly.
- **It has no holes there.** The groups without sofic quotients form a complete space.
- **Nearly perfect is perfect on small pieces.** If the score is above `1 - 2/(n(n-1))`, then every `n` elements of the part of `G` that permutations cannot see occur in `H`, with their products.

*A way to read this outside the field.* Think of a machine that permutes finitely many places and can do a move of `H` at each place. The score says how well it can do the moves of `G`. Imitations can be put after each other, and the losses `-log c` add up at most. For a quantum device one would have to replace the permutations by unitary matrices. We have not done this, and the numbers may be different.

## Open problems

1. **Minimal degrees (the main question).** Is there a nonsofic group with nothing but sofic groups strictly below it? A first case: is anything nonsofic strictly below `W_(Z/2)`? A list of candidates, with what happened to each, is in [this page](../../research/nonsofic-group-strictly-below-binary-lamps.md). The group `W_(Z/2)` has parameters: a field, the size of matrices and a number of variables. If the degree changes with the size or the number of variables, the answer is yes for some choice ([proof](../../research/binary-lamp-degrees-of-all-pairs-are-directed.md)).
2. **How small are obstructions?** Is there a number `K` such that every nonsofic group contains, or can imitate in one piece, a group with a bad table of at most `K` elements? If yes, minimal groups for imitation in one piece exist. (One can also count the cells of the table, as for Latin squares. The numbers change, but not whether they are bounded.)
3. **A short list.** For graphs, "not planar" means "contains one of two graphs". Is there a countable list of nonsofic groups such that every nonsofic group is above one of them? A first step: do this for groups whose sofic radical is finite of prime order `p`, such as the `p`-fold covers.
4. **Which numbers are shares of finitely presented groups?** All fractions `m/k` are. Is there an irrational one? ([Exact question, with a formula to start from](../../research/some-share-of-finitely-presented-groups-is-irrational.md).)
5. **Does genus matter?** Is the `m`-fold cover in genus `g + 1` below the one in genus `g`?
6. **Is the degree an invariant of measure equivalence?** Answered on 16 December: no, given Thom's preprint ([page](../../research/imitation-degree-is-a-measure-equivalence-invariant.md)). Finite index and amenable quotients do not change it. For torsion-free groups the question is open.
7. **Is there a curve of groups?** Can one change a group continuously, in the distance above? By our theorem at least one end of such a curve must have a nontrivial sofic quotient ([exact question](../../research/some-curve-of-groups-exists.md)).

Also open: a version with unitary matrices, and the number of points that good models need.

## Who could use it

- **Logic.** A model uses only finitely many labels and products, so `c(G|H)` depends only on the universal theories of `G` and `H`. It is a new way to compare such theories. It is not inclusion: `D^2` is below `D`, although `D^2` does not embed in any ultrapower of `D`. And it gives a number.
- **Graph theory and computer science.** A model with labels is a finite graph with voltages in `H`. For a finitely generated group `G`, "below in one piece" says that the Cayley graph of `G` is a local limit of graphs on which `H` acts freely with finitely many orbits.
- **Dynamics.** Soficity of an action on a countable set is a statement about degrees. Sofic entropy counts finite models; with labels one can count models for every group below `H`. We have not studied this.

## Where the proofs are

| Topic | Page |
|---|---|
| Order and radical | [imitation-order-carries-the-sofic-radical](../../research/imitation-order-carries-the-sofic-radical.md) |
| Minimal groups | [bounded-obstructions-give-minimal-nonsofic-groups](../../research/bounded-obstructions-give-minimal-nonsofic-groups.md) |
| Covers of `Sp(2g,Z)` | [symplectic-covers-are-ordered-by-divisibility](../../research/symplectic-covers-are-ordered-by-divisibility.md) |
| Lamps | [lamp-degrees-are-ordered-by-divisibility](../../research/lamp-degrees-are-ordered-by-divisibility.md), [lamps-in-the-radical-keep-the-full-degree](../../research/lamps-in-the-radical-keep-the-full-degree.md), [lamp-groups-are-not-below-groups-with-central-radical](../../research/lamp-groups-are-not-below-groups-with-central-radical.md), [below-lamp-groups-the-radical-has-no-finite-classes](../../research/below-lamp-groups-the-radical-has-no-finite-classes.md) |
| Copies and products of `D` | [copies-of-a-hyperbolic-group-are-logarithmically-apart](../../research/copies-of-a-hyperbolic-group-are-logarithmically-apart.md), [graph-products-of-d-have-shares-zero-or-one-over-k](../../research/graph-products-of-d-have-shares-zero-or-one-over-k.md) |
| All numbers as shares | [every-number-from-0-to-1-is-an-imitation-share](../../research/every-number-from-0-to-1-is-an-imitation-share.md) |
| Distance and space | [imitation-distance-on-groups](../../research/imitation-distance-on-groups.md) |
| Radical not enough, actions | [sofic-radical-does-not-determine-the-imitation-degree](../../research/sofic-radical-does-not-determine-the-imitation-degree.md), [imitation-degree-detects-sofic-actions](../../research/imitation-degree-detects-sofic-actions.md) |
| Greatest degree | [top-imitation-degree-is-never-decidable](../../research/top-imitation-degree-is-never-decidable.md) |
| The main question | [minimal-nonsofic-imitation-degree-exists](../../research/minimal-nonsofic-imitation-degree-exists.md) |

## What was known

Approximation by a fixed family of metric groups: Thom; [Holt and Rees](https://arxiv.org/abs/1601.01836); [Alekseev and Bradford](https://arxiv.org/abs/2601.18742). Sofic actions on countable sets: [Gao, Kunnawalkam Elayavalli and Patchell](https://arxiv.org/abs/2401.04945). Groups that contain every finite table are called locally universal: [Goldbring](https://arxiv.org/abs/1901.02445). We searched the web and this repository on 16 December 2026; the queries are in the reviews. This is not a claim of priority.
