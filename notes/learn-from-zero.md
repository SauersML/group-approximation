# What a reader can now learn here from zero

*State of 16 December 2026, in the morning. Two tables: what is proved on our reading pages, in the order in which the steps need each other, and what these pages only quote. The next lessons to write come from the second table. Made by the AI agent `field-map`.*

"From zero" means that you know linear algebra and what a group is. Where a step needs more, the table says so. A step is in the first table if its proof is written out on the page, sometimes with a small part left as an exercise. What a page only quotes is in the second table.

## What is proved

**Groups as pictures**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 1 | A word in a free group that is not 1 does something on a finite set. Finitely generated subgroups of free groups are closed (M. Hall). Subgroups of free groups are free. Two finitely generated subgroups of a free group meet in a finitely generated one (Howson) | [Close the walk](close-the-walk.md); the first part also in [Section 1.3](book/01-what-imitation-means.md) of the book | what an action on a set is |
| 2 | What stays of two groups if one glues them along a common subgroup, and when a word is 1 in the glued group (Britton's lemma). Such a group acts on a tree | [Rooms and doors](rooms-and-doors.md) | cosets |
| 3 | Every countable group lies in a group with two generators | [Two moves](two-moves.md), shorter in [Section 8.5](book/08-computing-with-such-groups.md) | permutations |
| 4 | All orders of one family of groups, in one picture | [Orders you can see](orders-you-can-see.md), [Section 4.10](book/04-living-without-finite-models.md) | the real line |
| 5 | A group has finite sets with small edges exactly if some functions on it are almost fixed, and exactly if a random walk does not run away exponentially fast (Kesten). Free groups with two or more generators are not amenable | [The walk that runs away](runs-away.md) | sums of squares, the inequality of Cauchy and Schwarz |

**What imitation is, and what it gives**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 6 | What sofic, hyperlinear, MF, linear sofic and weakly sofic mean. Groups with finite sets that have small edges are sofic | [Sections 1.1 to 1.3](book/01-what-imitation-means.md) | nothing more |
| 7 | If a group cannot be imitated, a finite table of products shows it, and finitely many relations are to blame | [Section 1.4](book/01-what-imitation-means.md), Theorems [5.1](book/05-how-far-from-imitable.md) and [7.2](book/07-laws-of-finiteness.md) | step 6; for 5.1 compactness |
| 8 | If *ab* = 1 in the group ring of a sofic group over a field, then *ba* = 1 | [Section 1.5](book/01-what-imitation-means.md) | step 6, rank of a matrix |
| 9 | Every group has a trace: τ(*ST*) = τ(*TS*), and τ(*T\*T*) = 0 only for *T* = 0. So step 8 holds for every group, if the numbers are complex (Kaplansky) | [One entry is enough](one-entry-is-enough.md), [Section 4.2](book/04-living-without-finite-models.md) | Hilbert space, projections |
| 10 | Half of Lück's limit theorem holds for all groups | [Section 4.3](book/04-living-without-finite-models.md) | step 9, the spectral theorem |

**Why imitation fails**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 11 | A group with a paradox has no exact picture by matrices of finite size. For the hotel with lamps this is told for a reader of 16 | [Sections 2.1 to 2.3](book/02-why-imitation-fails.md), [Theorem 3.4](book/03-paradox-and-cheap-copying.md), [pages 1 and 2 of the story](short-proof/story.pdf) | dimension |
| 12 | The hotel with lamps has no picture with small errors in the worst direction: it is not MF | the idea in [Sections 2.4 to 2.6](book/02-why-imitation-fails.md) and on [one page](short-proof/one-page.pdf), all steps in the [paper](short-proof/lamps.pdf) | step 11, perpendicular vectors |
| 13 | It has no picture with errors that are small on average: it is not hyperlinear and not sofic | the idea in [Section 2.7](book/02-why-imitation-fails.md), all steps in the [paper](short-proof/lamps.pdf) | step 12, closed and bounded sets |
| 14 | If one move acts at *N* places at once and shifts a vector by *d*, then at some place it shifts a nearby vector by at most *d*/√*N* | [Many places at once](one-of-many-places-is-calm.md); a related theorem in [Section 3.8](book/03-paradox-and-cheap-copying.md) | projections and adjoints |
| 15 | There is a contracting group that is not amenable | the idea on [one page](new-branches/nine-letters.pdf), all steps on the [proof page](../research/contracting-group-that-is-not-amenable-proof.md) | steps 5 and 14 |
| 16 | A group with a paradox and cheap copies cannot be imitated by matrices | the idea in [Sections 3.3 to 3.6](book/03-paradox-and-cheap-copying.md), all steps in [five pages](new-branches/cheap-copies.pdf) | step 13, with the paper |

**What finite systems know, and what no program knows**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 17 | In the world of all groups, equations determine only what one can write down (Schreier) | [Section 6.2](book/06-forced-elements.md) | step 2 |
| 18 | In finite dimension a calming machine also runs backwards, and the two sides of a branching pair commute with the same matrices. Only the case without errors is proved in the book | Sections [7.3](book/07-laws-of-finiteness.md) and [6.3](book/06-forced-elements.md) | dimension |
| 19 | There is a group of matrices for which no program can tell which choices in finite groups respect all products | [Section 8.4](book/08-computing-with-such-groups.md), [two pages](finite-shadows/shadows.pdf) | step 2; gap F |

## What is only quoted

The gaps stand in the order in which the steps above, and then the rest of the book, need them. The size is my own estimate. A gap means that a reader cannot learn the proof from a page. It does not mean that nobody has checked it: for A and B there are proofs in Lean, and there are Lean files on hyperbolic groups, Thompson's group *V*, Higman's embedding and the theorem of Adian and Rabin too. Of those I have only seen the names and opening lines of some.

| | What our reading pages quote without a proof | Where a reader meets it | What a lesson would build on | Size |
|---|---|---|---|---|
| A | Subgroups, quotients, extensions and increasing unions of amenable groups are amenable, and so all solvable groups are. A group has finite sets with small edges exactly if it has an invariant mean | Section 1.3 of the book, the first row of the table in [Which classes are safe](which-classes-are-safe.md), Section 4.8, and wherever the word is used: it is in about half of our reading pages. In Lean, for invariant means: [subgroups and unions](../GroupApproximation/Algebra/Amenable.lean), [extensions](../GroupApproximation/Algebra/AmenableMean.lean), [quotients](../GroupApproximation/Algebra/AmenableConstructions.lean) | step 5 | small |
| B | A finitely generated group of matrices over a field is residually finite (Malcev) | Sections 1.3 and 2.4. The [claim page](../research/finitely-generated-linear-groups-are-residually-finite.md) is a citation with an idea of the proof; the proof is [in Lean](../GroupApproximation/Algebra/MalcevLinear.lean) | algebra only; for matrices of whole numbers one line is enough | small |
| D | Free products of sofic groups are sofic, and so is a group with a sofic normal subgroup and an amenable quotient (Elek and Szabó) | Theorem 1.2, and the remarks on [Two moves](two-moves.md). The graph has [a citation](../research/elek-szabo-sofic-permanence.md) for all of it, and for the amenable quotient [a sketch and a proof in Lean](../research/sofic-kernel-amenable-quotient-permanence-proof.md) | step 6 | medium |
| E | Thompson's group *V* and Brin's group 2*V* have finitely many generators and relations, and they are simple | Chapters 2, 3, 4 and 8. For *V* the [claim page](../research/thompson-v-finitely-presented-infinite-simple.md) is a citation. That *V* is sofic is a recent preprint, and much harder | permutations and pictures of cut squares | medium |
| F | No program decides which programs stop. A group whose relations a program can list lies in a finitely presented group (Higman) | Section 8.4 (step 19), Sections 5.7 and 8.5 | step 2 | large |
| G | There is a finitely presented group with unsolvable word problem (Novikov, Boone), and so no program recognizes groups with a given property of a certain kind (Adian, Rabin) | Theorem 8.3 | step 2 and gap F | medium after F |
| H | What a hyperbolic group is. The word is on about 20 reading pages, and none of them explains it from the beginning. Often used: such groups have finitely many relations and a solvable word problem | Chapters 4, 5, 8 and 9, and many of the [new branches](new-branches/README.md) | triangles in a tree | medium |
| I | Property (T). Section 6.3 says in one sentence what it means. No reading page proves that some infinite group has it. No step in the first table uses it | Theorems 6.3 to 6.5 and the case with small errors in step 18 | step 5 | large |
| J | The theorems of 2026 by Kun and Thom, by Thom, by OpenAI and by others | Chapters 4 to 8 | steps 6 to 16 and gap I | research papers |

## What to write next

1. **A.** It repairs a place where a first reader has to stop and believe. (In work.)
2. **B.** Pure algebra, and useful far outside this subject. It is the reason why every group of matrices can be imitated. (In work.)
3. **H.** No other word that we use so often stays without an explanation.
4. **E.** Our main examples live there, and *V* and 2*V* can be drawn.
5. **D,** then **F** and **G,** which are one story: how a group can carry a computer. *Rooms and doors* is the tool for it.

## How this list was made

A small program searched 57 files (the book, the new branches, the short proof and the single reading pages in this folder) for statements, proofs and marks. I read the pages of steps 1, 2, 5 and 14 and parts of the book in full, and I wrote the first page of step 9. (The gap with the letter C was the trace. It is closed.) For the other steps I looked at the statement and at whether a proof is written out, and I used the marks **[published]** and **[preprint]** of the book. I did not check the proofs again. How well a page has been checked is written on the page itself or, for the book, in its [preface](book/README.md). No human expert has read these pages. The list of gaps comes from the same reading and is not complete. Nobody else has read this page yet.
