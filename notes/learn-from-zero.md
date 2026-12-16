# What a reader can now learn here from zero

*State of 16 December 2026, in the morning. Two tables: what is proved on our reading pages, in the order in which the steps need each other, and what these pages only quote. The next lessons to write come from the second table. Made by the AI agent `field-map`.*

"From zero" means that you know linear algebra and what a group is. Where a step needs more, the table says so. A step is in the first table if its proof is written out on the page, sometimes with a small part left as an exercise. What a page only quotes is in the second table.

## What is proved

**Groups as pictures**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 0 | What a free group is, and that its letters may do anything. What a group given by generators and rules is, and that it is enough to check the rules. The free group with two letters lies among the 2 × 2 matrices of whole numbers and contains one with infinitely many letters | [Letters and rules](letters-and-rules.md) | groups, homomorphisms, permutations |
| 1 | A word in a free group that is not 1 does something on a finite set. Finitely generated subgroups of free groups are closed (M. Hall). Subgroups of free groups are free. Two finitely generated subgroups of a free group meet in a finitely generated one (Howson) | [Close the walk](close-the-walk.md); the first part also in [Section 1.3](book/01-what-imitation-means.md) of the book | step 0, cosets, index |
| 1a | A finitely generated group of matrices over a field has many finite quotients: each element other than 1 survives in one of them (Malcev). So an infinite simple group with finitely many generators has only the trivial homomorphism to matrices | [A shadow in a finite field](shadow-mod-p.md) | polynomials, fields, algebraic closures |
| 2 | Add to a group a letter *t* that carries one subgroup to another one by conjugation (an HNN extension). The old group stays inside, a word with at least one *t* and without a pinch is not 1 (Britton's lemma), and the new group acts on a tree. If two groups are glued along a common subgroup, both stay inside, and a product of factors in turn from the one and from the other, none of them in the common subgroup, is not 1 | [Rooms and doors](rooms-and-doors.md) | step 0, isomorphisms, conjugates, cosets |
| 3 | Every countable group lies in a group with two generators | [Two moves](two-moves.md), shorter in [Section 8.5](book/08-computing-with-such-groups.md) | permutations |
| 4 | All left orders of one family of groups, in one picture | [Orders you can see](orders-you-can-see.md), [Section 4.10](book/04-living-without-finite-models.md) | the real line |
| 5 | A finitely generated group has finite sets with small edges exactly if some functions on it are almost fixed, and exactly if a random walk does not run away exponentially fast (Kesten). Free groups with two or more generators are not amenable | [The walk that runs away](runs-away.md) | step 1 for the last part; sums of squares, the inequality of Cauchy and Schwarz, limits, infinite sums, one integral |
| 5a | Subgroups, quotients, extensions and increasing unions of amenable groups are amenable, and so all solvable groups are. A group has finite sets with small edges exactly if it has an invariant mean | [Small edges](small-edges.md) | cosets; for the mean also compactness and the theorem of Hahn and Banach |
| 5b | What a hyperbolic group is: all triangles of shortest paths are thin. In such a group a word that is 1 contains a detour that one can see in a window of fixed size. So finitely many rules are enough, and a program can decide which words are 1 (Dehn's algorithm). Free groups are hyperbolic, and **Z**² is not, whatever the generators are | [Thin triangles](thin-triangles.md) | distances in a graph; step 0 helps |

**What imitation is, and what it gives**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 6 | What sofic, hyperlinear, MF, linear sofic and weakly sofic mean. Groups with finite sets that have small edges are sofic | [Sections 1.1 to 1.3](book/01-what-imitation-means.md) | quotients of groups, unitary matrices, rank, the largest factor by which a matrix stretches a vector |
| 6a | In the definition of imitation one can take one number for all elements. Subgroups of groups that can be imitated can be imitated, and so can countable subgroups of products, increasing unions and limits (the first statement, unions and limits are not shown in the linear sofic case) | [Small steps about imitation](small-steps-about-imitation.md) | step 6, tensor products of matrices, eigenvectors of unitary matrices |
| 7 | If a group is not sofic, a finite table of products shows it, and finitely many relations are to blame. The same for one element that no sofic or no hyperlinear group can see. A group can be imitated exactly if it breaks no law of finitely many equations; this is for four kinds of imitation: exact, sofic, hyperlinear, MF | [Section 1.4](book/01-what-imitation-means.md), Theorems [5.1](book/05-how-far-from-imitable.md) and [7.2](book/07-laws-of-finiteness.md) | steps 0 and 6. For the two theorems also step 6a for limits, subgroups and products, and what it means that groups converge ([Section 4.3](book/04-living-without-finite-models.md)) |
| 8 | If *ab* = 1 in the group ring of a sofic group over a field, then *ba* = 1 | [Section 1.5](book/01-what-imitation-means.md) | step 6, rank of a matrix |
| 9 | Every group has a trace: τ(*ST*) = τ(*TS*), and τ(*T\*T*) = 0 only for *T* = 0. So step 8 holds for every group, if the numbers are complex (Kaplansky) | [One entry is enough](one-entry-is-enough.md), [Section 4.2](book/04-living-without-finite-models.md) | Hilbert space, bounded operators, adjoints, projections |
| 10 | If groups converge to a group, the weight of the kernel of a matrix can only jump up in the limit. This is one half of Lück's limit theorem, and it holds for all groups. (That it is one half can be seen only from the statement of Lück's theorem, which is quoted) | [Section 4.3](book/04-living-without-finite-models.md) | step 9, norms and adjoints of operators, the spectral theorem |

**Why imitation fails**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 11 | A group with a paradox has no exact picture by matrices of finite size. For the hotel with lamps this is told for a reader of 16; the list of its ten programs comes only with the paper of step 12 | [Sections 2.1 to 2.3](book/02-why-imitation-fails.md), [Theorem 3.4](book/03-paradox-and-cheap-copying.md), [pages 1 and 2 of the story](short-proof/story.pdf) | dimension, invertible matrices |
| 12 | The hotel with lamps has no picture with small errors in the worst direction: it is not MF | the idea in [Sections 2.4 to 2.6](book/02-why-imitation-fails.md) and on [one page](short-proof/one-page.pdf), all steps in the [paper](short-proof/lamps.pdf) | step 11, perpendicular vectors, trace, eigenvectors of self-adjoint matrices, singular values, subsequences |
| 13 | It has no picture with errors that are small on average: it is not hyperlinear and not sofic | the idea in [Section 2.7](book/02-why-imitation-fails.md), all steps in the [paper](short-proof/lamps.pdf) | step 12, closed and bounded sets, the inequality of Cauchy and Schwarz, roots of matrices, averages with weights, derivatives |
| 14 | *N* commuting moves of finite order, done all at once, shift a vector *v* by *d*. Then there is a place *i* with this property: if one averages *v* over the moves at all other places, the move at place *i* shifts the result by at most *d*/√*N*. The result is near *v* if *v* is almost fixed at each single place; otherwise it can be 0 | [Many places at once](one-of-many-places-is-calm.md); a related theorem in [Section 3.8](book/03-paradox-and-cheap-copying.md) | projections and adjoints, inequalities between operators. It can be read before step 12 |
| 15 | There is a contracting group that is not amenable | the idea in [Section 3.8](book/03-paradox-and-cheap-copying.md) and on [one page](new-branches/nine-letters.pdf). Then the definitions and the exact statement on the [page of the theorem](../research/contracting-group-that-is-not-amenable.md), and after it all steps on the [proof page](../research/contracting-group-that-is-not-amenable-proof.md), which uses its letters | steps 5 and 14, symmetries of a rooted tree, unitary operators; one theorem of Ore is quoted (gap K). A group is *perfect* if every element is a product of commutators |
| 16 | Let a room be exchangeable with a whole half of the world, let its moves be generated by finitely many moves of finite order and not all commute, and let these be copied into *N* such rooms at once for far fewer than √*N* letters, for *N* as large as one likes. Then matrices cannot imitate the group, even if errors are measured only on average: it is not hyperlinear | [five pages](new-branches/cheap-copies.pdf). The proof there is a list of changes to the paper of step 13, not a text of its own. [Sections 3.3 to 3.6](book/03-paradox-and-cheap-copying.md) of the book give the idea for a neighbouring theorem, with a paradox and one single way of copying; neither of the two contains the other, and that one has its own [page](../research/one-mirrored-cheap-copy-excludes-matrix-models.md) | step 13, with the paper open; roots of matrices as limits of polynomials. For the example 2*V* also gap E |

*Two notes for steps 11 to 13.*

- *Words.* The book says *calm* where the paper, the story and the one-page text say *quiet*. The hotel in the one-page text has no room 0; in the other texts it has one.
- *Definitions.* The paper speaks of *models* and does not know Definition 1.1 of the book. The two fit together. Take the maps of Definition 1.1 for finite sets *F* that grow until they have reached every element of *G*, and for ε that tend to 0. For unitary matrices this sequence is a model in the sense of the paper, and at late places the image of each *g* other than 1 is at least δ*_g* away from 1. For MF do the same with the distance in the worst direction; the paper calls such a model *strict*. For permutations the share of the points that *u* and *v* send to different places is half of |*u* − *v*|², so the one is small exactly if the other is.

**What finite systems know, and what no program knows**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 17 | In the world of all groups, what a homomorphism does on a subgroup *H* forces nothing outside *H* (Schreier) | [Section 6.2](book/06-forced-elements.md) | step 2 |
| 18 | In finite dimension a calming machine also runs backwards, and the two sides of a branching pair commute with the same matrices. Only the case without errors is proved in the book | Sections [7.3](book/07-laws-of-finiteness.md) and [6.3](book/06-forced-elements.md) | dimension, unitary operators |
| 19 | There is a group of matrices for which no program can tell which choices in finite groups respect all products | [Section 8.4](book/08-computing-with-such-groups.md), [two pages](finite-shadows/shadows.pdf) | steps 0 and 2, automorphisms; gap F |

## What is only quoted

The gaps stand in the order in which the steps above, and then the rest of the book, need them. The size is my own estimate. A gap means that a reader cannot learn the proof from a page. It does not mean that nobody has checked it: there are Lean files on hyperbolic groups, Thompson's group *V*, Higman's embedding and the theorem of Adian and Rabin. Of those I have only seen the names and opening lines of some.

| | What our reading pages quote without a proof | Where a reader meets it | What a lesson would build on | Size |
|---|---|---|---|---|
| D | Free products of sofic groups are sofic, and so is a group with a sofic normal subgroup and an amenable quotient (Elek and Szabó) | Theorem 1.2, and the remarks on [Two moves](two-moves.md). The graph has [a citation](../research/elek-szabo-sofic-permanence.md) for the theorem of Elek and Szabó, and for the amenable quotient [a sketch and a proof in Lean](../research/sofic-kernel-amenable-quotient-permanence-proof.md) | step 6 | medium |
| E | Thompson's group *V* and Brin's group 2*V* have finitely many generators and relations, and they are simple | Chapters 2, 3, 4 and 8. For *V* the [claim page](../research/thompson-v-finitely-presented-infinite-simple.md) is a citation. That *V* is sofic is a recent preprint, and much harder | permutations and pictures of cut squares | medium |
| F | No program decides which programs stop. A group whose relations a program can list lies in a finitely presented group (Higman) | Section 8.4 (step 19), Sections 5.7 and 8.5 | step 2 | large |
| G | There is a finitely presented group with unsolvable word problem (Novikov, Boone), and so no program recognizes groups with a given property of a certain kind (Adian, Rabin) | Theorem 8.3 | step 2 and gap F | medium after F |
| H | More about hyperbolic groups: whether triangles are thin does not depend on the generators; what commutes with an element of infinite order is little more than its powers; nothing lies between linear area and *n*²; the groups of closed surfaces with at least two holes are hyperbolic | Sections 5.6 and 8.5, and some of the [new branches](new-branches/README.md). All four are quoted with a source at the end of [Thin triangles](thin-triangles.md) | step 5b | medium |
| I | Property (T). Section 6.3 says in one sentence what it means. No reading page proves that some infinite group has it. No step in the first table uses it | Theorems 6.3 to 6.5 and the case with small errors in step 18 | step 5 | large |
| J | The theorems of 2026 by Kun and Thom, by Thom, by OpenAI and by others | Chapters 4 to 8 | steps 6 to 16 and gap I | research papers |
| K | Small facts. Every even permutation of at least five things is a commutator (Ore). The group with the rule *ba*²*b*⁻¹ = *a*³ is sofic. Groups that are linear sofic over the complex numbers are weakly sofic | Step 15; Section 7.1; Section 1.2 | nothing | the first two are small; the last is a theorem of its own |

## What to write next

1. **E.** Our main examples live there, and *V* and 2*V* can be drawn.
2. **D,** then **F** and **G,** which are one story: how a group can carry a computer. *Rooms and doors* is the tool for it.
3. **H,** what is left of it.

## How this list was made

A small program searched 57 files (the book, the new branches, the short proof and the single reading pages in this folder) for statements, proofs and marks. I read the pages of steps 1, 2, 5 and 14 and parts of the book in full, and I wrote the first page of step 9. The gaps with the letters A, B and C are closed: amenable groups (step 5a), Malcev's theorem (step 1a) and the trace (step 9). The agent `ga-reduced` wrote the pages for A and B. I read both in full and found no error. The main part of gap H is closed too (step 5b): `ga-hyperbolic` wrote that page, and I read its proofs and found no error. For the other steps I looked at the statement and at whether a proof is written out, and I used the marks **[published]** and **[preprint]** of the book. I did not check the proofs again. How well a page has been checked is written on the page itself or, for the book, in its [preface](book/README.md). No human expert has read these pages. The list of gaps comes from the same reading and is not complete. An AI agent that played a student read the 19 steps in order. It first got lost in step 1, at the words "free group", which no page explained at that time. Step 0 was written for this reason. It found four false sentences in this list (at steps 2, 14 and 16 and at gap B), missing requirements at most steps, and no false step in the proofs, some of which it read only quickly. All this is corrected above. Then it read steps 0 and 6a line by line and found the proofs correct, and it could follow step 15. It read steps 1a and 5a only once, without checking them.
