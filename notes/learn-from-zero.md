# What a reader can now learn here from zero

**What this is about.** An infinite group is hard to look at. So one tries to imitate it by finite things: by permutations of finitely many points, or by matrices. For many groups this works as well as one likes. For some it fails, as one knows since 2026, and no program can tell from a list of rules which case one has. The pages below lead there from the beginning, with proofs. "From zero" means that you know linear algebra and what a group is. Where a step needs more, the table says so.

**Two minutes before you begin.**

- *A coin.* Draw a square of four cells, two above and two below, and put a coin on a cell of the upper row. `g`: the coin goes to the other cell of its row. `h`: it goes to the other cell of its column. After `g`, `h`, `g`, `h` it is back, as if nothing had happened. Now add a rule: whenever `g` is done in the upper row, turn the coin over. After `g`, `h`, `g`, `h` it is back in its cell, with the *other* side up. The four cells alone forget a part of the walk; the two sides of the coin remember it. In the same way finite pictures of a group forget something, and one builds better ones over them.
- *A hotel.* The rooms 0, 1, 2, 3, ... are all full. Each guest moves one room on. Now room 0 is free, and everybody still has a room. In a finite hotel this is impossible. But it is *nearly* possible: in a hotel with a thousand rooms let everybody move one room on, and the guest of the last room goes to room 0. Only this one guest goes wrong, one in a thousand. In a larger hotel it is one in a million. So finite hotels can imitate this move, with as small a share of errors as one likes. The surprise of 2026 is that for some groups even this is impossible: every finite picture, however large, goes wrong at a fixed share of its points, or some move that should do something does almost nothing in it. Such a group lives in another hotel, one with lamps: number 4 below.

**If you have one evening, read these five,** in this order. They have about 9400 words together.

1. [Letters and rules](letters-and-rules.md): what a group given by letters and rules is.
2. [Close the walk](close-the-walk.md): the first finite pictures of an infinite group. You need cosets, and you can stop before "Next door".
3. [Sections 1.1 to 1.3](book/01-what-imitation-means.md) of the book: what it means to imitate a group, and who can be imitated.
4. [Sections 2.1 to 2.3](book/02-why-imitation-fails.md) of the book: a hotel with lamps, and why it has no exact picture. (That small errors do not help is the harder part; it comes in Sections 2.4 to 2.7.)
5. [What no program can recognize](what-no-program-can-recognize.md): a row of dominoes. Believe three facts: two groups that are glued along a common subgroup both stay inside; for some group with finitely many rules no program decides which words are 1; and one group with finitely many rules, called 2*V*, cannot be imitated.

**If you have more time, choose a road.** The numbers are the steps of the tables below.

- *Why some groups cannot be imitated:* 6, 11, 14, 12, 13.
- *How to build groups that can be imitated:* 0, 1, 2, 5a, 6, 6a, 6b.
- *What no program knows:* 0, 2, 6, 2a, 2b.
- *Two famous groups, one of a ribbon and one of a square:* 0, 3a, 3b, 3d.
- *Amenable groups:* 0, 1, 5, 5a, 5c.
- *Hyperbolic groups:* 0, 5b, 5d, 5e.

In 2026 many old questions about these groups were answered, most of them outside of this project. [The theorems of 2026](theorems-of-2026.md) says what was proved, by whom, and what is still open. Read its first table after step 6 and its second after step 9. [What is left](what-is-left.md) is for the end: eight open questions, who asked them, and which answer would settle which others.

The first group of tables says what is proved on our reading pages, roughly in the order in which the steps need each other. A step is there if its proof is written out, sometimes with a small part left as an exercise. What these pages only quote is in the last table. *State of 16 December 2026; made by the AI agent `field-map`.*

## What is proved

**Groups as pictures**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 0 | What a group given by letters and rules is. In a free group there are no rules, and the letters may do anything | [Letters and rules](letters-and-rules.md) | groups, homomorphisms, permutations |
| 1 | Each word in a free group that is not 1 moves something on a finite set. So free groups have exact finite pictures. Subgroups of free groups are free | [Close the walk](close-the-walk.md); the first part also in [Section 1.3](book/01-what-imitation-means.md) of the book | step 0, cosets, index |
| 1a | In a finitely generated group of matrices over a field each element other than 1 survives in some finite quotient (Malcev) | [A shadow in a finite field](shadow-mod-p.md) | polynomials, fields, algebraic closures |
| 2 | One can add a letter that carries one subgroup to an isomorphic one, or glue two groups along a common subgroup. Nothing in the old groups gets lost, and one can see which words with the new letter are not 1 (Britton) | [Rooms and doors](rooms-and-doors.md) | step 0, isomorphisms, conjugates, cosets |
| 2a | For some group with finitely many rules no program decides which words are 1 (Novikov, Boone). Which groups lie inside groups with finitely many rules (Higman) | [Groups that run programs](groups-that-run-programs.md) | steps 0 and 2; that Turing machines can do what any program does is used without proof |
| 2b | No program can tell from a finite list of rules whether the group is trivial, whether it is finite, or whether it can be imitated (Adian, Rabin) | [What no program can recognize](what-no-program-can-recognize.md) | steps 0, 2 and Section 5 of 2a; for the last part also step 6 and the group 2*V*: it has finitely many rules (step 3d) and cannot be imitated (step 16) |
| 3 | Every countable group lies in a group with two generators | [Two moves](two-moves.md), shorter in [Section 8.5](book/08-computing-with-such-groups.md) | permutations |
| 3c | Every even permutation of at least five things is a commutator of two even ones (Ore) | [Even permutations and a mirror](even-permutations-and-a-mirror.md) | permutations and their cycles |
| 3a | Cut a ribbon and glue it again: these moves form Thompson's group *V*. With a square one gets Brin's group 2*V*. Both are infinite and simple, and finitely many moves generate them. The square can do the same thing in many rooms at once for few letters, the ribbon cannot | [Ribbon and square](ribbon-and-square.md) | quotient groups, conjugates; step 1a for what it says about exact finite pictures. That 2*V* cannot be imitated is quoted there, with its limits |
| 3b | Thompson's group *V* needs only finitely many rules. All of them follow from stories of tearing and joining with at most eight pieces | [The rules of the ribbon](rules-of-the-ribbon.md) | step 0 and the first part of 3a |
| 3d | Brin's group 2*V* needs only finitely many rules too. One new kind of small closed walk is enough: tear a sheet in both directions, in either order | [The rules of the square](rules-of-the-square.md) | steps 3a and 3b, with 3b open |
| 4 | All left orders of one family of groups, in one picture | [Orders you can see](orders-you-can-see.md), [Section 4.10](book/04-living-without-finite-models.md) | the real line |
| 5 | A finitely generated group is *amenable*, that is, it has finite sets with small edges, exactly if the chance that a random walk is back at its start does not shrink exponentially fast (Kesten). Free groups with two or more letters are not amenable | [The walk that runs away](runs-away.md) | step 1 for the last part; sums of squares, the inequality of Cauchy and Schwarz, limits, infinite sums, one integral |
| 5a | Subgroups, quotients, extensions and increasing unions of amenable groups are amenable. So all solvable groups are | [Small edges](small-edges.md) | cosets; for one more description, by a mean, also compactness and the theorem of Hahn and Banach |
| 5b | In a hyperbolic group all triangles are thin. So a word that is 1 shows a detour in a small window, finitely many rules are enough, and a program can decide which words are 1 | [Thin triangles](thin-triangles.md). After it, as an overview without proofs: [Which hyperbolic groups have finite pictures?](new-branches/which-hyperbolic-groups-have-finite-pictures.md) | distances in a graph; step 0 helps |
| 5d | Push a closed walk over one cell of the map after the other until nothing is left. If the number of pushes grows more slowly than *n*² for walks with *n* steps, then it grows at most like *n*, and the group is hyperbolic. So the choice of the letters does not matter for being hyperbolic, and the group of the closed surface with two holes is hyperbolic | [Nothing between n and n²](nothing-between-n-and-n-squared.md) | step 5b; a tiling of the hyperbolic plane by octagons and Euler's formula are quoted |
| 5e | In a hyperbolic group the elements that commute with an element *g* of infinite order are the powers of *g*, up to finitely many. So a hyperbolic group does not contain **Z**² | [Sliding along a road](sliding-along-a-road.md) | the first part of step 5b, cosets |
| 5c | A group with at least five elements is *not* amenable exactly if, for each finite set that is not empty, copies without overlaps can fill the group, when each copy may take at most one extra element from a finite list of places, the same list for all copies | [The statement](../research/nonamenable-groups-need-one-extra-element-per-copy.md) and [the proof](../research/nonamenable-groups-need-one-extra-element-per-copy-proof.md) | the definition in step 5a; Hall's marriage theorem, Zorn's lemma. That groups in which every element has order 1 or 3 are locally finite is quoted (Burnside) |

**What imitation is, and what it gives**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 6 | What the five kinds of imitation are. *Sofic*: by permutations, with errors at a small share of the points. *Hyperlinear*: by matrices, with errors that are small on average. *MF*: by matrices, with errors that are small in every direction. The other two are called linear sofic and weakly sofic. Amenable groups are sofic | [Sections 1.1 to 1.3](book/01-what-imitation-means.md) | quotients of groups, unitary matrices, rank, the largest factor by which a matrix stretches a vector |
| 6a | Countable subgroups of products of groups that can be imitated can be imitated. So can limits and increasing unions (not shown for linear sofic groups) | [Small steps about imitation](small-steps-about-imitation.md) | step 6, tensor products of matrices, eigenvectors of unitary matrices |
| 6b | An amenable group on top of a sofic one gives a sofic group. Free products of sofic groups are sofic | [Floors](floors.md) | steps 1, 2, 5a and 6a |
| 6c | If matrices can imitate a group, with errors measured by the rank, then finite groups can imitate it: linear sofic groups are weakly sofic | [From matrices to finite groups](from-matrices-to-finite-groups.md) | steps 1a and 6, determinants |
| 7 | If a group is not sofic, a finite table of products shows it. A group can be imitated exactly if it breaks no law of finitely many equations (for four kinds: exact, sofic, hyperlinear, MF) | [Section 1.4](book/01-what-imitation-means.md), Theorems [5.1](book/05-how-far-from-imitable.md) and [7.2](book/07-laws-of-finiteness.md) | steps 0 and 6. For the two theorems also step 6a for limits, subgroups and products, and what it means that groups converge ([Section 4.3](book/04-living-without-finite-models.md)) |
| 8 | If *ab* = 1 in the group ring of a sofic group over a field, then *ba* = 1 | [Section 1.5](book/01-what-imitation-means.md) | step 6, rank of a matrix |
| 9 | Every group has a trace. So step 8 holds for every group, if the numbers are complex (Kaplansky) | [One entry is enough](one-entry-is-enough.md), [Section 4.2](book/04-living-without-finite-models.md) | Hilbert space, bounded operators, adjoints, projections |
| 10 | If groups converge to a group, the weight of the kernel of a matrix can only jump up in the limit. This is one half of a theorem of Lück | [Section 4.3](book/04-living-without-finite-models.md) | step 9, norms and adjoints of operators, the spectral theorem |

**Why imitation fails**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 11 | A group with a paradox, such as the hotel with lamps, has no exact picture by matrices of finite size | [Sections 2.1 to 2.3](book/02-why-imitation-fails.md), [Theorem 3.4](book/03-paradox-and-cheap-copying.md), [pages 1 and 2 of the story](short-proof/story.pdf) | dimension, invertible matrices. The list of the ten programs of the hotel comes only with the paper of step 12 |
| 12 | The hotel with lamps has no picture with small errors in the worst direction: it is not MF | the idea in [Sections 2.4 to 2.6](book/02-why-imitation-fails.md) and on [one page](short-proof/one-page.pdf), all steps in the [paper](short-proof/lamps.pdf) | step 11, perpendicular vectors, trace, eigenvectors of self-adjoint matrices, singular values, subsequences |
| 13 | It has no picture with errors that are small on average: it is not hyperlinear and not sofic | the idea in [Section 2.7](book/02-why-imitation-fails.md), all steps in the [paper](short-proof/lamps.pdf) | step 12, closed and bounded sets, the inequality of Cauchy and Schwarz, roots of matrices, averages with weights, derivatives |
| 14 | *N* commuting moves of finite order, done all at once, shift a vector by *d*. Then one of the moves shifts a certain average of this vector by at most *d*/√*N* (this average can be 0, unless the vector is almost fixed at each single place) | [Many places at once](one-of-many-places-is-calm.md); a related theorem in [Section 3.8](book/03-paradox-and-cheap-copying.md) | projections and adjoints, inequalities between operators. It can be read before step 12 |
| 15 | There is a contracting group that is not amenable | the idea in [Section 3.8](book/03-paradox-and-cheap-copying.md) and on [one page](new-branches/nine-letters.pdf). Then the definitions and the exact statement on the [page of the theorem](../research/contracting-group-that-is-not-amenable.md), and after it all steps on the [proof page](../research/contracting-group-that-is-not-amenable-proof.md), which uses its letters | steps 5 and 14, symmetries of a rooted tree, unitary operators; step 3c for a theorem of Ore. A group is *perfect* if every element is a product of commutators |
| 16 | Let each room of a group be exchangeable with a whole half of the world. Let a few moves that do not all commute be copied into *N* such rooms at once for far fewer than √*N* letters, for *N* as large as one likes. Then matrices cannot imitate the group, even if errors are measured only on average. Each of the two conditions alone is harmless. (The text has the exact conditions.) An example is 2*V* | [five pages](new-branches/cheap-copies.pdf). The proof there is a list of changes to the paper of step 13, not a text of its own. [Sections 3.3 to 3.6](book/03-paradox-and-cheap-copying.md) of the book give the idea for a neighbouring theorem, with a paradox and one single way of copying; neither of the two contains the other, and that one has its own [page](../research/one-mirrored-cheap-copy-excludes-matrix-models.md) | step 13, with the paper open; roots of matrices as limits of polynomials. For the example 2*V* also step 3a |

*Two notes for steps 11 to 13.*

- *Words.* The book says *calm* where the paper, the story and the one-page text say *quiet*. The hotel in the one-page text has no room 0; in the other texts it has one.
- *Definitions.* The paper speaks of *models* and does not know Definition 1.1 of the book. The two fit together. Take the maps of Definition 1.1 for finite sets *F* that grow until they have reached every element of *G*, and for ε that tend to 0. For unitary matrices this sequence is a model in the sense of the paper, and at late places the image of each *g* other than 1 is at least δ*_g* away from 1. For MF do the same with the distance in the worst direction; the paper calls such a model *strict*. For permutations the share of the points that *u* and *v* send to different places is half of |*u* − *v*|², so the one is small exactly if the other is.

**What finite systems know, and what no program knows**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 17 | In the world of all groups, what a homomorphism does on a subgroup *H* forces nothing outside *H* (Schreier) | [Section 6.2](book/06-forced-elements.md) | step 2 |
| 18 | In finite dimension a calming machine also runs backwards, and the two sides of a branching pair commute with the same matrices. Only the case without errors is proved in the book | Sections [7.3](book/07-laws-of-finiteness.md) and [6.3](book/06-forced-elements.md) | dimension, unitary operators |
| 19 | There is a group of matrices for which no program can tell which choices in finite groups respect all products | [Section 8.4](book/08-computing-with-such-groups.md), [two pages](finite-shadows/shadows.pdf) | steps 0, 2 and 2a, automorphisms |

## What is only quoted

The gaps stand in the order in which the steps above, and then the rest of the book, need them. The size is my own estimate. A gap means that a reader cannot learn the proof from one of our pages. It does not mean that nobody has checked it.

| | What our reading pages quote without a proof | Where a reader meets it | What a lesson would build on | Size |
|---|---|---|---|---|
| E | Thompson's group *V* is sofic. This is a recent preprint, see [The theorems of 2026](theorems-of-2026.md) | Chapters 1 to 4 | steps 3a and 6 | research paper |
| I | Property (T) of the groups in these theorems. [Almost at rest](almost-at-rest.md) explains the property and proves it for one infinite group, but not for the groups of Theorem 6.3. No step in the first table uses it | Theorems 6.3 to 6.5 and the case with small errors in step 18 | step 5a | large |
| J | The proofs of the theorems of 2026 by Kun and Thom, by Thom, by OpenAI and by others. [One page](theorems-of-2026.md) says what they state | Chapters 4 to 8 | steps 6 to 16 and gap I | research papers |

## What to write next

Nothing is planned. What is left in the last table are theorems from research papers, and property (T), which no proof in the steps uses.

## How this list was made

- *The list.* A small program searched 57 files (the book, the new branches, the short proof and the single reading pages in this folder) for statements, proofs and marks. For each step I looked at the statement and at whether a proof is written out, and I used the marks **[published]** and **[preprint]** of the book. I read the pages of steps 1, 2, 5 and 14 and parts of the book in full. I did not check the other proofs again.
- *Closed gaps.* The letters that are missing in the last table are closed: A by step 5a and B by step 1a (written by `ga-reduced`; I read both in full and found no error), C by step 9, D by 6b, F by 2a, G by 2b, K by 3c and 6c. Most of E is closed by steps 3a, 3b and 3d, and H by steps 5b (written by `ga-hyperbolic`; I read its proofs and found no error), 5d and 5e. I wrote the pages of steps 2a, 2b, 3a, 3b, 3c, 3d, 5d, 5e, 6b and 6c and the first page of step 9.
- *A test reader.* An AI agent that played a student read the first 19 steps in order. It got lost first in step 1, at the words "free group", which no page explained at that time; so step 0 was written. It found four false sentences in this list, missing requirements at most steps, and no false step in the proofs, some of which it read only quickly. All this is corrected. Then it read steps 0 and 6a line by line and found the proofs correct, and it could follow step 15. It read steps 1a and 5a only once, without checking them.
- *Limits.* How well a page has been checked is written on the page itself or, for the book, in its [preface](book/README.md). No human expert has read these pages. The list of gaps is not complete.
