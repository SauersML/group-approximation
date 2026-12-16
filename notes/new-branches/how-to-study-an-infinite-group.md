# How to study an infinite group that nothing finite can imitate

A field guide, 16 December 2026. For readers who know what a group is.

For a long time there was one method for almost everything: replace the infinite group by something finite that is right about any finitely many products, up to a small error; count there; carry the answer back. In 2026 groups were found for which this is impossible. So how can we study them at all?

**Short answer: the way one studies an animal that does not fit into a cage. Watch what it does.** Let it order things, walk on trees, fill space with tiles, carry robots, solve puzzles. None of this needs a finite model. This page goes through twelve tools. For each: what it sees, what it cannot see, one theorem, and one group without finite models on which it still works.

**Words.** *Finite models* are here permutations of finite sets, or unitary matrices of finite size, that multiply almost like the group and keep different elements apart, with errors measured on average. A group is *sofic* if permutations can do this, and *hyperlinear* if matrices can. Sofic groups are hyperlinear. (For a much wider notion, all finite groups with all reasonable distances, nobody knows a group without models. So the title is a little bold.) *Amenable* means that one can take fair averages over the group. Amenable groups are sofic.

**How sure is it?** *Published*: a journal, a book or a standard fact. *Preprint*: public, not refereed. *Here*: a written proof in this repository, read by AI agents and by no human expert. *Lean*: checked by a computer. The linked page has the exact statement, the credits and the status, and if this guide and the page disagree, the page is right.

## Two groups to practise on

**`2V`, a group of bakers** (M. Brin). Take a square of dough. Cut it by halving, again and again, some pieces upright and some across. Cut a second square into the same number of pieces in another way. Now send the pieces of the first square to those of the second, by stretching and shifting, without turning them. All these moves together form `2V`. Finitely many of them generate all others. The group is simple, and **no finite models exist, neither permutations nor matrices** ([Lean](../../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md); the definitions there were read by AI agents only).

**`L`, a group on the line.** A certain countable group of maps of the line to itself that never turn the line around; [it is not hyperlinear](../../research/left-orderable-group-that-is-not-hyperlinear.md) (*here*).

## The tools

### 1. Orders

- *Picture.* Moves of the line that keep left and right. Fix a list of all fractions, and say `g < h` if at the first fraction that they send to different places `g` sends it further to the left.
- *Sees* that nothing comes back: if `g > 1`, then `g² > g > 1`, and so on, so no element except 1 has finite order.
- *Theorem* (published). A countable group has an order with `g < h ⇒ kg < kh` exactly if it acts on the line in this way, with only 1 acting trivially. Its group ring over a field has no zero divisors.
- *Without finite models.* `L` has such an order. So we know at once that `ab = 0` only if `a = 0` or `b = 0` in its group ring, and no finite model was used.
- *Cannot see* whether finite models exist: even if [every nontrivial finitely generated subgroup maps onto the integers](../../research/locally-indicable-group-that-is-not-hyperlinear.md) there may be none (*here*). For orders that are invariant from both sides [this is open](../../research/bi-orderable-group-that-is-not-mf.md). And it says nothing about groups with elements of finite order, such as `2V`.

### 2. Trees and gluing

- *Picture.* The free group with two generators walks on a tree with four branches at each point.
- *Sees* how a group is glued from smaller ones along common parts. Every finite subgroup sits in one of the parts, up to conjugation (Serre, published).
- *Theorem* (*here*). [If a group acts on a tree with two independent directions, without a common end, and only 1 fixes the whole limit set](../../research/general-type-hyperbolic-actions-are-monotileable.md), then every finite subset lies in a finite tile (tool 3).
- *Without finite models.* `L` is glued, and its order is read off from its tree.
- *Cannot see* a group that always stands still. [In every action of `2V` on a tree some point is fixed](../../research/brin-thompson-2v-has-property-fw.md) (*here*, and it rests on another result of the same kind about `2V`). And gluing can create the trouble: two copies of a group with very good finite models, glued along a subgroup, may form a group that is not sofic (Kun and Thom, [preprint](https://arxiv.org/abs/2608.06222)).

### 3. Tiles

- *Picture.* One shape, and copies of it that fill the whole group without gaps or overlaps.
- *Sees* how a finite piece fits into the whole.
- *Theorem* (*here*). [If a group acts on a space and has nontrivial elements that move only points in a set as small as you like](../../research/micro-supported-groups-are-monotileable.md), then every finite subset lies in a finite tile.
- *Without finite models.* `2V` is such a group: in every small piece of dough one can knead. So every finite subset of `2V` lies in a tile, although no finite model helps to find it.
- *Cannot see:* we do not know. Whether every finite subset of *every* group lies in a tile [is an open question](../../research/every-group-is-monotileable.md) of Chou and Weiss.

### 4. Robots

![Robots on groups](../../research/artifacts/ga-tarski/robots.svg)

- *Picture.* Robots with finite memory walk on the group. They notice each other only when they stand on the same place.
- *Sees* straight lines, that is, elements of infinite order.
- *Theorem* (*here*). To visit all places of an infinite group [one needs two robots, or three, or no finite number is enough](../../research/finite-robot-teams-on-infinite-groups.md). The last case occurs exactly if every element has finite order.
- *Without finite models.* Can a program foretell whether a team will ever stop? On `2V` [already for two robots it cannot](../../research/fate-of-robot-teams-on-groups.md) (*here*; the main steps are due to others). On some groups that are not sofic three robots are needed for this, and on some it can be foretold for teams of every size.
- *Cannot see* whether finite models exist: each of these three cases also occurs among sofic groups.

### 5. Puzzles with holes

![One hole passes through a star with three corridors](../sliding-puzzles/star.svg)

- *Picture.* The fifteen puzzle on an infinite board, full of tiles. A hole comes in from infinity, walks around, and leaves again.
- *Sees* the ways to infinity of a board, and, apart from three simple kinds of boards, [nothing else](../../research/op-infinite-puzzle-boards-told-apart-by-ends.md).
- *Theorem* (*here*). [If all ways to infinity are corridors, the group of all reachable orders is amenable. If one of them is not, it is huge.](../../research/op-infinite-puzzle-groups-houghton-or-huge.md) On the infinite chessboard [one single hole is enough for every order](../../research/op-one-hole-is-enough-on-the-infinite-chessboard.md).
- *Without finite models.* Number the squares of the chessboard by the elements of `2V`. To multiply by `g` is a new order of the tiles, so one walk of one hole does it. More generally: *a board can play a group without finite models exactly if one of its ways to infinity is not a corridor.* (If all are corridors, the group is amenable, and so are its subgroups. If one is not, choose infinitely many squares that converge to it. Every permutation of these squares that fixes all other squares [is allowed](../../research/op-infinite-sliding-puzzles-reach-what-ends-allow.md). So every countable group can act there as it acts on itself.)
- *Cannot see* which group is played: the chessboard plays all countable groups.

### 6. Growth

- *Picture.* How many places can you reach in `n` steps?
- *Sees* the difference between a flat world and one that branches.
- *Theorem* (published, Gromov). The number stays below a power of `n` exactly if the group has a nilpotent subgroup of finite index. Such groups have very good finite models.
- *Without finite models.* Here growth only gives a warning. If it is slower than exponential, the group is amenable, hence sofic. *So a finitely generated group without finite models always grows exponentially.*
- *Cannot see* anything more: the free group with two generators grows exponentially too, and it is sofic.

### 7. Random infinite networks

- *Picture.* Drop yourself at a random place of a network and look around as far as you can. Is there a finite network that looks the same, for the same share of places?
- *Sees* how often each local pattern occurs.
- *Theorem* (*here*). Take infinite networks with at most three neighbours at each place in which no place is preferred. [A typical one is not a limit of finite networks](../../research/typical-infinite-networks-have-no-finite-models.md). *Typical* is meant in the sense of Baire, not of probability. That such networks exist at all was shown before by Bowen, Chapman, Lubotzky and Vidick ([preprint](https://arxiv.org/abs/2408.00110)).
- *Without finite models.* [There is a network with at most three neighbours at each place whose symmetries are exactly `2V`](../../research/rigid-graphs-are-limits-iff-their-group-is-sofic.md) (*here*). At some radius all finite networks look different from it.
- *Cannot see* a single place: one local pattern alone always occurs in a finite network too.

### 8. Crowds

- *Picture.* A house with infinitely many floors, up and down, over the ground `G`. One person stands at each place. In each round neighbours may change places. Can everybody go up one floor?
- *Sees* amenability, and nothing else as long as one asks only "possible or not".
- *Theorem* (*here*). [If `G` is amenable, never. If not, in five rounds, for suitable generators](../../research/a-crowd-goes-up-in-five-rounds-or-never.md).
- *Without finite models.* `2V` is not amenable, so the crowd over it goes up. A cousin of this tool asks [how few rises can pay for all the falls](escher-staircase.md). It looks at finite worlds, so it says nothing about `2V`.
- *Cannot see* the difference between `2V` and the free group.

### 9. The price of copying

- *Picture.* You want to do the same thing in `N` places at once. How many moves does it cost?
- *Sees* why some groups have no finite models. Of all tools here it comes nearest to the reason.
- *Theorem* (*here*). [Whoever can copy in a certain mirrored way, with fewer than `√N` letters for `N` copies, has no matrix models](../../research/one-mirrored-cheap-copy-excludes-matrix-models.md).
- *Without finite models.* [`2V` pays about `log N`. Thompson's group `V`, which uses one side of the square only, pays about `N`](../../research/exact-copying-prices-of-v-and-2v.md), and it [is sofic](../../research/thompson-v-is-sofic.md) (preprint).
- *Cannot see* groups that fail for another reason. Hyperbolic groups without elements of finite order, if they are not abelian, cannot copy themselves at all inside themselves ([price infinite](../../research/intrinsic-copying-price-of-a-group.md), *here*), and [some of them are not sofic](../../research/nonsofic-hyperbolic-group.md) (preprint of Sandhu and Thom).

### 10. Hosts

- *Picture.* A wild animal in a well-built house: a group with endless rules inside a group with finitely many rules.
- *Sees* what a computer can know about the rules.
- *Theorem* (published, Higman). A finitely generated group lies in a finitely presented one exactly if a program can list its relations. *And* it lies in a finitely presented *simple* group exactly if a program can decide which words are trivial ([OpenAI](../../research/boone-higman-conjecture.md), with a Lean proof by its authors).
- *Without finite models.* Good properties can be kept on the way into the house, for example [the order of tool 1](../../research/higman-theorem-for-classes-closed-under-extension.md) (published for orders from the left). This gives [a group with finitely many rules in which every nontrivial finitely generated subgroup maps onto the integers, and which has no finite models](../../research/fp-locally-indicable-group-that-is-not-hyperlinear.md) (*here*).
- *Cannot see* whether finite models exist: `2V` and the free group are both guests of finitely presented simple groups.

### 11. What no program can compute

- *Picture.* Two bakers' recipes. Do they give the same dough? A program can tell. If I repeat one recipe, will the dough ever be as in the beginning? No program can tell for all recipes.
- *Sees* how much of a group can be written in a finite book.
- *Theorem* (published, Belk and Bleak). [In `2V` a program can decide which products are trivial, but not which elements have finite order](../../research/belk-bleak-2v-torsion-problem-is-undecidable.md).
- *Without finite models.* That theorem is about such a group. No finite model is needed, and none exists.
- *Cannot see* whether finite models exist: the same happens in [a solvable group](../../research/fate-of-robot-teams-on-groups.md), and solvable groups are sofic.

### 12. How good is the best imitation?

- *Picture.* A parrot that knows nothing about the language and makes sounds at random is right now and then. Is there a parrot in between, better than chance and not perfect?
- *Sees* the size of the smallest possible error.
- *Theorem* (*here*). [If a group contains a copy of its own square `G x G`, then matrices imitate it perfectly, or no better than by guessing](../../research/imitation-by-matrices-is-perfect-or-guessing.md). The smallest error is 0 or `√3 - 1 = 0.732...`, and nothing in between.
- *Without finite models.* `2V` contains its own square. So its best error is 0.732.
- *Cannot see* groups that do not contain their square: nobody knows which errors occur there.

## And the scale

One tool of the old time remains almost whole. Every group acts on its own space of square-summable functions, and there one can say "this part is one third of the whole". By weighing in this way OpenAI proved that [certain systems of equations over a group](../../research/nonsingular-systems-over-groups-are-solvable.md) can be solved in a larger group, for *every* group (preprint). What is lost is arithmetic: [an integral matrix over a group without finite models can have the eigenvalue 1/2](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md) (*here*). More about this in [life after sofic](life-after-sofic.md), and which old theorems survive is listed in [what finite models were for](what-finite-models-were-for.md).

## Tool against question

Can the tool tell apart infinite, finitely generated groups that differ in the property at the top? **Yes**: always. **One way**: some answer of the tool settles the question for some groups. **No**: every answer that the tool can give occurs on both sides. **Empty**: we do not know. *Finite models* means here sofic on one side and not sofic on the other.

| Tool, and what we ask it | amenable or not? | finite models or not? | all elements of finite order or not? | What it says about `2V` |
|---|---|---|---|---|
| 1. Is there an order from the left? | no | no | one way | no, since `2V` has elements of finite order |
| 1b. Is there an order from both sides? | no |   | one way | no |
| 2. Which actions on trees? | one way | one way | one way | it always fixes a point |
| 3. Which finite sets are tiles, and how do they tile? | one way | one way | one way | every finite set lies in a tile |
| 4. How many robots see everything, and what can be foretold? | one way | one way | **yes** | three see everything; two cannot be foretold |
| 5. Which boards can play it? | one way | one way | one way | the chessboard, with one walk of one hole for each element |
| 6. How fast does it grow? | one way | one way | one way | exponentially |
| 7. Is its network a limit of finite ones? | one way | **yes**, for suitable generators | no | not for suitable generators |
| 8. Can the crowd go up? | **yes** | one way | no | yes, in five rounds for suitable generators |
| 9. What do `N` copies cost, made by conjugation? | one way | one way | one way | about `log N` letters |
| 10. Does it lie in a simple group with finitely many rules? | no | no | no | yes, in itself |
| 11. Can a program decide which words are trivial, and which have finite order? | no | no | one way | the first yes, the second no |
| 12. How good is the best imitation by matrices? | one way | one way |   | no better than guessing |
| Scale: how much do kernels weigh? | one way | one way | **yes** | the first `L²`-number is 0 |

**Reasons.** `F` is the free group with two generators, `Γ` is Grigorchuk's group. In `Γ` every element has finite order, and `Γ` is amenable.

- *Rows 1, 1b.* An order excludes elements of finite order. Orders from both sides exist on `Z` and on `F`. An order from the left exists on `Z` and on [a finitely generated group, close to `L`, that is not hyperlinear and has solvable word problem](../../research/fp-left-orderable-group-that-is-not-hyperlinear.md). None exists on `Z × Z/2`, and none on `2V`.
- *Row 2.* Two independent directions on a tree give a free subgroup, so the group is not amenable. A group that acts freely on a tree is free, so it has finite models. If all elements have finite order, a finitely generated group always fixes a point (Serre, published).
- *Row 3.* In an amenable group every tile has a random tiling that looks the same from every place, and in a group with a free subgroup some tile has none. If the group does not have enough finite quotients to tell its elements apart, some tile can never be laid periodically. So if all tiles can, there are finite models. [All this is here](../../research/never-periodic-tiles-by-growth-degree.md). On `Z` every tiling is periodic (Newman, published). In an infinite group with an element of finite order that is not 1 some tiling is not: the powers of this element form a tile with uncountably many tilings, and only countably many tilings can be periodic.
- *Row 4.* Two robots are enough only if a copy of `Z` has finite index. That is the only case that settles the first two questions.
- *Row 5.* A board with corridors only plays amenable groups. They are subgroups of Houghton's groups, and there a finitely generated group in which all elements have finite order is finite.
- *Row 6.* See tool 6. An infinite group that grows like a power of `n` contains an element of infinite order.
- *Row 7.* If the network is not a limit, the group is not sofic. For the third question: both answers occur for groups with elements of infinite order (`Z`, `2V`), and both for groups without (`Γ`, and [groups that are not sofic](../../research/periodic-minimal-nonsofic-unbounded-exponent.md), from a preprint).
- *Row 8.* If the crowd cannot rise, the group is amenable, so it has finite models. `Z` and `Γ` are both amenable, `F` and the free Burnside groups of large odd exponent are both not (Adian, published).
- *Row 9.* For the second question see tool 9. If a group is not abelian, has finite abelianization, and `N` copies cost less than `√N`, [it is not amenable](../../research/proper-actions-make-every-copying-expensive.md). If all elements have finite order, there are no such copies at any price: if `gAg⁻¹` lies in `A` and `g` has finite order, then `gAg⁻¹ = A`, and two copies that commute would make `A` abelian.
- *Row 10.* The answer depends only on whether a program can decide which words are trivial, and [this can be as hard as one likes in groups in which all elements have finite order](../../research/four-robots-see-the-jump-of-the-word-problem.md), which can be chosen amenable. Take products of such a group with `Z`, `F` or `2V` for the other cases.
- *Row 11.* `Z`, `F` and the group in row 1 have the answer "yes, yes"; `2V` and a [solvable group](../../research/fate-of-robot-teams-on-groups.md) have "yes, no". For the answers that begin with "no" take products with the group of row 10. If all elements have finite order, the second question is trivial, so the answer "no" to it settles the last column.
- *Row 12.* A positive error excludes matrices, so also permutations, so also amenability. Whether error 0 gives permutations is a famous open question.
- *Scale.* The first `L²`-number of an infinite amenable group is 0 (Cheeger and Gromov, published). The eigenvalue 1/2 excludes finite models by permutations (Thom, published). The kernel of `1 - g` weighs `1/n` if `g` has the finite order `n`, and nothing if `g` has infinite order. For `2V` see [fixed price one](../../research/micro-supported-groups-have-fixed-price-one.md).

## The empty cells are the next problems

1. **Orders from both sides against finite models.** Is every group with a two-sided order sofic, or hyperlinear? For errors measured by the worst case [the answer is no](../../research/bi-orderable-group-that-is-not-mf.md) (*here*).
2. **Best imitation against finite order.** We know no group in which all elements have finite order and which matrices cannot imitate. For permutations there are such groups (row 7). Tool 9 cannot help, by the reason in row 9.

Two more questions stand behind cells that are not empty.

3. **Tiles.** Is there any group with a finite subset that lies in no finite tile? And does Grigorchuk's group have a tile that can never be laid periodically?
4. **Copying by other means.** If the copies need not be made by conjugation, also a group in which all elements have finite order can copy itself. [A subgroup of finite index in Grigorchuk's group](../../research/inner-copying-prices-of-classical-groups.md) does it for at most about `N²` letters, and it needs at least `√N`. Is there such a group that pays only about `log N`? It cannot be amenable.

For 2, for the second question in 3, and for 4 we looked only in this repository. More open cells, for classes of groups instead of tools, are in [which classes of groups are safe](../which-classes-are-safe.md).

## What this page is

A guide, not a new result. The theorems belong to the authors named on the linked pages. The remark on boards under tool 5 and the short reasons for the table were added here. The guide was written by an AI agent. Another AI agent tried to break this remark, the table and the open problems, and found two cells that were wrongly left empty, a question that was not exact, and some missing reasons. They are repaired, and nobody has read the repairs again. The other sentences were compared with the linked pages by the writer only.
