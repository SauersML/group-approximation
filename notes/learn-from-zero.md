# What a reader can now learn here from zero

**What this is about.** An infinite group is hard to look at. So one tries to imitate it by finite things: by permutations of finitely many points, or by matrices. For many groups this works as well as one likes. For some it fails, as one knows since 2026, and no program can tell from a list of rules which case one has. The pages below lead there from the beginning, with proofs. "From zero" means that you know linear algebra and what a group is. Where a step needs more, the table says so.

**If you have one evening, read these five,** in this order. They have about 9400 words together.

1. [Letters and rules](letters-and-rules.md): what a group given by letters and rules is.
2. [Close the walk](close-the-walk.md): the first finite pictures of an infinite group. You need cosets for the second half, and you can stop before "Next door".
3. [Sections 1.1 to 1.3](book/01-what-imitation-means.md) of the book: what it means to imitate a group, and who can be imitated.
4. [Sections 2.1 to 2.3](book/02-why-imitation-fails.md) of the book: a hotel with lamps, and why it has no exact picture. (That small errors do not help is the harder part; it comes in Sections 2.4 to 2.7.)
5. [What no program can recognize](what-no-program-can-recognize.md): a row of dominoes. Believe three facts: two groups that are glued along a common subgroup both stay inside; for some group with finitely many rules no program decides which words are 1; and one group with finitely many rules, called 2*V*, cannot be imitated.

**If you have more time, choose a road.** The numbers are the steps of the tables below.

- *Why some groups cannot be imitated:* 6, 11, 14, 12, 13.
- *How to build groups that can be imitated:* 0, 1, 2, 5a, 6, 6a, 6b.
- *What no program knows:* 0, 2, 2a, 2b.
- *Two famous groups, one of a ribbon and one of a square:* 0, 3a, 3b.
- *Amenable groups and hyperbolic groups:* 0, 1, 5, 5a, 5c, 5b.

The first group of tables says what is proved on our reading pages, roughly in the order in which the steps need each other. A step is there if its proof is written out, sometimes with a small part left as an exercise. What these pages only quote is in the last table. *State of 16 December 2026; made by the AI agent `field-map`.*

## What is proved

**Groups as pictures**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 0 | What a free group is, and that its letters may do anything. What a group given by generators and rules is, and that it is enough to check the rules. The free group with two letters lies among the 2 × 2 matrices of whole numbers and contains one with infinitely many letters | [Letters and rules](letters-and-rules.md) | groups, homomorphisms, permutations |
| 1 | A word in a free group that is not 1 does something on a finite set. Finitely generated subgroups of free groups are closed (M. Hall). Subgroups of free groups are free. Two finitely generated subgroups of a free group meet in a finitely generated one (Howson) | [Close the walk](close-the-walk.md); the first part also in [Section 1.3](book/01-what-imitation-means.md) of the book | step 0, cosets, index |
| 1a | A finitely generated group of matrices over a field has many finite quotients: each element other than 1 survives in one of them (Malcev). So an infinite simple group with finitely many generators has only the trivial homomorphism to matrices | [A shadow in a finite field](shadow-mod-p.md) | polynomials, fields, algebraic closures |
| 2 | Add to a group a letter *t* that carries one subgroup to another one by conjugation. The old group stays inside, and one can see which words with *t* are not 1 (Britton's lemma). The same for two groups glued along a common subgroup. The new group acts on a tree | [Rooms and doors](rooms-and-doors.md) | step 0, isomorphisms, conjugates, cosets |
| 2a | There is a group with finitely many rules for which no program decides which words are 1 (Novikov, Boone). A group with finitely many generators lies in a finitely presented group exactly if a program can list its relations (Higman) | [Groups that run programs](groups-that-run-programs.md) | steps 0 and 2; that Turing machines can do what any program does is used without proof |
| 2b | No program recognizes, from a finite list of rules, whether a group is trivial, finite, commutative or amenable, and none can tell whether it is sofic, hyperlinear or MF (Adian, Rabin) | [What no program can recognize](what-no-program-can-recognize.md) | steps 0, 2 and Section 5 of 2a; for the last three properties also step 6, and 2*V* is quoted |
| 3 | Every countable group lies in a group with two generators | [Two moves](two-moves.md), shorter in [Section 8.5](book/08-computing-with-such-groups.md) | permutations |
| 3a | What Thompson's group *V* (cut a ribbon and glue it again) and Brin's group 2*V* (the same with a square) are. Both are infinite and simple, and finitely many swaps generate each of them. To do the same thing in *N* rooms costs about log *N* letters on the square, and a multiple of *N* letters on the ribbon | [Ribbon and square](ribbon-and-square.md) | quotient groups, conjugates; step 1a for what it says about exact finite pictures. That 2*V* cannot be imitated is quoted there, with its limits |
| 3b | Thompson's group *V* needs only finitely many rules. Each move of the ribbon is a story of tearing and joining, each rule is a story that comes back, and stories with at most eight pieces are enough | [The rules of the ribbon](rules-of-the-ribbon.md) | step 0 and the first part of 3a |
| 4 | All left orders of one family of groups, in one picture | [Orders you can see](orders-you-can-see.md), [Section 4.10](book/04-living-without-finite-models.md) | the real line |
| 5 | A finitely generated group has finite sets with small edges exactly if some functions on it are almost fixed, and exactly if a random walk does not run away exponentially fast (Kesten). Free groups with two or more generators are not amenable | [The walk that runs away](runs-away.md) | step 1 for the last part; sums of squares, the inequality of Cauchy and Schwarz, limits, infinite sums, one integral |
| 5a | Subgroups, quotients, extensions and increasing unions of amenable groups are amenable, and so all solvable groups are. A group has finite sets with small edges exactly if it has an invariant mean | [Small edges](small-edges.md) | cosets; for the mean also compactness and the theorem of Hahn and Banach |
| 5b | What a hyperbolic group is: all triangles of shortest paths are thin. In such a group a word that is 1 contains a detour that one can see in a window of fixed size. So finitely many rules are enough, and a program can decide which words are 1 (Dehn's algorithm). Free groups are hyperbolic, and **Z**² is not, whatever the generators are | [Thin triangles](thin-triangles.md). After it, as an overview without proofs: [Which hyperbolic groups have finite pictures?](new-branches/which-hyperbolic-groups-have-finite-pictures.md) | distances in a graph; step 0 helps |
| 5c | Another picture of amenability. Take a group with at least five elements and lay out copies of a finite set in it. The group is *not* amenable exactly if for each finite set one can fill the whole group in this way, when each copy may take at most one extra element from a fixed finite list of places | [The statement](../research/nonamenable-groups-need-one-extra-element-per-copy.md) and [the proof](../research/nonamenable-groups-need-one-extra-element-per-copy-proof.md) | the definition in step 5a; Hall's marriage theorem, Zorn's lemma. That groups in which every element has order 1 or 3 are locally finite is quoted (Burnside) |

**What imitation is, and what it gives**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 6 | What sofic, hyperlinear, MF, linear sofic and weakly sofic mean. Groups with finite sets that have small edges are sofic | [Sections 1.1 to 1.3](book/01-what-imitation-means.md) | quotients of groups, unitary matrices, rank, the largest factor by which a matrix stretches a vector |
| 6a | In the definition of imitation one can take one number for all elements. Subgroups of groups that can be imitated can be imitated, and so can countable subgroups of products, increasing unions and limits (the first statement, unions and limits are not shown in the linear sofic case) | [Small steps about imitation](small-steps-about-imitation.md) | step 6, tensor products of matrices, eigenvectors of unitary matrices |
| 6b | A group is sofic if it has a sofic normal subgroup with an amenable quotient. Free products of sofic groups are sofic. The group with the rule *ba*²*b*⁻¹ = *a*³ is sofic, although some finite part of it has no exact finite picture | [Floors](floors.md) | steps 1, 2, 5a and 6a |
| 7 | If a group is not sofic, a finite table of products shows it, and finitely many relations are to blame. The same for one element that no sofic or no hyperlinear group can see. A group can be imitated exactly if it breaks no law of finitely many equations; this is for four kinds of imitation: exact, sofic, hyperlinear, MF | [Section 1.4](book/01-what-imitation-means.md), Theorems [5.1](book/05-how-far-from-imitable.md) and [7.2](book/07-laws-of-finiteness.md) | steps 0 and 6. For the two theorems also step 6a for limits, subgroups and products, and what it means that groups converge ([Section 4.3](book/04-living-without-finite-models.md)) |
| 8 | If *ab* = 1 in the group ring of a sofic group over a field, then *ba* = 1 | [Section 1.5](book/01-what-imitation-means.md) | step 6, rank of a matrix |
| 9 | Every group has a trace: τ(*ST*) = τ(*TS*), and τ(*T\*T*) = 0 only for *T* = 0. So step 8 holds for every group, if the numbers are complex (Kaplansky) | [One entry is enough](one-entry-is-enough.md), [Section 4.2](book/04-living-without-finite-models.md) | Hilbert space, bounded operators, adjoints, projections |
| 10 | If groups converge to a group, the weight of the kernel of a matrix can only jump up in the limit. This is one half of Lück's limit theorem, and it holds for all groups. (That it is one half can be seen only from the statement of Lück's theorem, which is quoted) | [Section 4.3](book/04-living-without-finite-models.md) | step 9, norms and adjoints of operators, the spectral theorem |

**Why imitation fails**

| | After this step you can prove | Where | It needs |
|---|---|---|---|
| 11 | A group with a paradox has no exact picture by matrices of finite size. For the hotel with lamps this is told for a reader aged 16; the list of its ten programs comes only with the paper of step 12 | [Sections 2.1 to 2.3](book/02-why-imitation-fails.md), [Theorem 3.4](book/03-paradox-and-cheap-copying.md), [pages 1 and 2 of the story](short-proof/story.pdf) | dimension, invertible matrices |
| 12 | The hotel with lamps has no picture with small errors in the worst direction: it is not MF | the idea in [Sections 2.4 to 2.6](book/02-why-imitation-fails.md) and on [one page](short-proof/one-page.pdf), all steps in the [paper](short-proof/lamps.pdf) | step 11, perpendicular vectors, trace, eigenvectors of self-adjoint matrices, singular values, subsequences |
| 13 | It has no picture with errors that are small on average: it is not hyperlinear and not sofic | the idea in [Section 2.7](book/02-why-imitation-fails.md), all steps in the [paper](short-proof/lamps.pdf) | step 12, closed and bounded sets, the inequality of Cauchy and Schwarz, roots of matrices, averages with weights, derivatives |
| 14 | *N* commuting moves of finite order, done all at once, shift a vector *v* by *d*. Then there is a place *i* with this property: if one averages *v* over the moves at all other places, the move at place *i* shifts the result by at most *d*/√*N*. The result is near *v* if *v* is almost fixed at each single place; otherwise it can be 0 | [Many places at once](one-of-many-places-is-calm.md); a related theorem in [Section 3.8](book/03-paradox-and-cheap-copying.md) | projections and adjoints, inequalities between operators. It can be read before step 12 |
| 15 | There is a contracting group that is not amenable | the idea in [Section 3.8](book/03-paradox-and-cheap-copying.md) and on [one page](new-branches/nine-letters.pdf). Then the definitions and the exact statement on the [page of the theorem](../research/contracting-group-that-is-not-amenable.md), and after it all steps on the [proof page](../research/contracting-group-that-is-not-amenable-proof.md), which uses its letters | steps 5 and 14, symmetries of a rooted tree, unitary operators; one theorem of Ore is quoted (gap K). A group is *perfect* if every element is a product of commutators |
| 16 | Let a room be exchangeable with a whole half of the world, let its moves be generated by finitely many moves of finite order and not all commute, and let these be copied into *N* such rooms at once for far fewer than √*N* letters, for *N* as large as one likes. Then matrices cannot imitate the group, even if errors are measured only on average: it is not hyperlinear | [five pages](new-branches/cheap-copies.pdf). The proof there is a list of changes to the paper of step 13, not a text of its own. [Sections 3.3 to 3.6](book/03-paradox-and-cheap-copying.md) of the book give the idea for a neighbouring theorem, with a paradox and one single way of copying; neither of the two contains the other, and that one has its own [page](../research/one-mirrored-cheap-copy-excludes-matrix-models.md) | step 13, with the paper open; roots of matrices as limits of polynomials. For the example 2*V* also step 3a |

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
| E | Brin's group 2*V* needs only finitely many rules (Brin). That *V* is sofic is a recent preprint, and much harder | Chapters 2, 3, 4 and 8 | steps 3a and 3b | medium |
| H | More about hyperbolic groups: whether triangles are thin does not depend on the generators; what commutes with an element of infinite order is little more than its powers; nothing lies between linear area and *n*²; the groups of closed surfaces with at least two holes are hyperbolic | Sections 5.6 and 8.5, and some of the [new branches](new-branches/README.md). All four are quoted with a source at the end of [Thin triangles](thin-triangles.md) | step 5b | medium |
| I | Property (T). Section 6.3 says in one sentence what it means. No reading page proves that some infinite group has it. No step in the first table uses it | Theorems 6.3 to 6.5 and the case with small errors in step 18 | step 5 | large |
| J | The theorems of 2026 by Kun and Thom, by Thom, by OpenAI and by others | Chapters 4 to 8 | steps 6 to 16 and gap I | research papers |
| K | Small facts. Every even permutation of at least five things is a commutator (Ore). Groups that are linear sofic over the complex numbers are weakly sofic | Step 15; Section 1.2 | nothing | the first is small; the second is a theorem of its own |

## What to write next

The facts about hyperbolic groups that are still only quoted (row H above).

## How this list was made

- *The list.* A small program searched 57 files (the book, the new branches, the short proof and the single reading pages in this folder) for statements, proofs and marks. For each step I looked at the statement and at whether a proof is written out, and I used the marks **[published]** and **[preprint]** of the book. I read the pages of steps 1, 2, 5 and 14 and parts of the book in full. I did not check the other proofs again.
- *Closed gaps.* The letters that are missing in the last table are closed: A by step 5a and B by step 1a (written by `ga-reduced`; I read both in full and found no error), C by step 9, D by 6b, F by 2a, G by 2b. Most of E is closed by steps 3a and 3b, and the main part of H by step 5b (written by `ga-hyperbolic`; I read its proofs and found no error). I wrote the pages of steps 2a, 2b, 3a, 3b and 6b and the first page of step 9.
- *A test reader.* An AI agent that played a student read the first 19 steps in order. It got lost first in step 1, at the words "free group", which no page explained at that time; so step 0 was written. It found four false sentences in this list, missing requirements at most steps, and no false step in the proofs, some of which it read only quickly. All this is corrected. Then it read steps 0 and 6a line by line and found the proofs correct, and it could follow step 15. It read steps 1a and 5a only once, without checking them.
- *Limits.* How well a page has been checked is written on the page itself or, for the book, in its [preface](book/README.md). No human expert has read these pages. The list of gaps is not complete.
