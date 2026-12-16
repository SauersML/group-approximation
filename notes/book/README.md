# Groups that no finite system can imitate

*A short book for people who want to start working on them. December 2026.*

A group is a collection of moves that can be combined and undone. For a long time the best way to study an infinite group was to replace it by something finite: shuffles of a finite list, or matrices of finite size, that are right about any finitely many moves up to a small error. In 2026 it turned out that this is not always possible. Some groups cannot be imitated by permutations, and not by unitary matrices either.

(The title is a little bolder than the truth. For the widest notion, imitation by arbitrary finite groups with arbitrary distances that do not change under multiplication from the left or the right, it is still open whether some group cannot be imitated. Chapter 1 has the exact list.)

So how do we study them? This book tries to answer that question. It is a guide and not a list of results. Each chapter asks one question in plain words, shows one picture, explains two or three theorems with the idea of the proof, gives exercises, and says what nobody knows.

You need linear algebra and the definition of a group. Where a chapter needs more, it says so.

## Chapters

| | Chapter | Question | Status |
|---|---|---|---|
| 1 | [What it means to imitate](01-what-imitation-means.md) | What is a finite imitation, and what was it good for? | ready |
| 2 | [Why imitation fails](02-why-imitation-fails.md) | What stops a finite system? | ready |
| 3 | [Paradox and cheap copying](03-paradox-and-cheap-copying.md) | Which two abilities can a finite system not have together? | ready |
| 4 | [Living without finite models](04-living-without-finite-models.md) | Which theorems survive, and what replaces the models? | ready |
| 5 | [How far from imitable?](05-how-far-from-imitable.md) | If finite systems are not enough, what else is needed? | ready |
| 6 | [Forced elements](06-forced-elements.md) | What do finite systems know that no word says? | ready |
| 7 | [Laws of finiteness](07-laws-of-finiteness.md) | Which laws hold for matrices of every size and fail beyond? | ready |
| 8 | [Computing with such groups](08-computing-with-such-groups.md) | What can a program decide? | ready |
| 9 | [Forty open problems](09-forty-open-problems.md) | Where to start? | ready |

## How far you can trust a statement

Every mathematical statement carries a mark, or stands next to a link that says more.

- **[published]** A theorem in a journal or a book, or a standard fact with a well-known proof.
- **[preprint]** A public paper that no journal has refereed yet. The recent papers of OpenAI and of Thom with coauthors are used here like published theorems. The link shows whose paper it is.
- **[written here]** The proof is in this repository. AI agents of this project have read it, and no human expert has.
- **[Lean]** A computer has checked the proof.
- **[guess]** Nobody has a proof. We say why we believe it.

Statements without a mark are proved on the spot, or left as exercises.

The book was written by an AI agent. One fresh AI reader went through each chapter before it was put here, and its corrections are in. Nobody has read the corrections again. Sections 2.9 and 3.8 were added later and have been read by one other AI agent. Sections 2.2 to 2.8 were written again on 16 December 2026, when the [short proof](../short-proof/README.md) they retell got a new version. A fresh AI agent compared them with it, and its corrections are in. The count in Sections 2.3 to 2.6 came with version 11 of the short proof on the same day. Another fresh AI agent read a draft, and its corrections are in, too. The same was done for Section 2.7, whose proof has a new ending in that version. The writer compared both with the paper as it was printed, and changed a few sentences. The closed walks and the knots in 1.3, the ladder at the end of 1.6, two parts of 2.9 (surfaces, and the best liar), the end of 3.4 (a group on the line), the end of 3.8 (nine letters for 82 copies), the end of 4.4 (the typical network), Section 4.8 (characters, and tilings at random), Section 4.9 (the view from far away), Section 4.11 (closed spaces), the last part of 6.3 (branching pairs), the errors in 5.1, the table and the puzzle in 7.1, the staircase in 7.2, the draw in 7.4, the robots in 8.2 and two parts of 8.5 (how fast $K(N)$ grows, and groups with easy word problems) were added on the same day. The writer compared them with the pages that they cite. The part of 6.3, the end of 3.4, Section 4.9 and the first two parts of 4.11 (the round horizon, and the way through cubes) were also compared with their pages by the AI agents that wrote the theorems, who are not independent readers. The same was done for the errors in 5.1, for the first paragraph of the puzzle in 7.1 and for the robots in 8.2, and the corrections are in. After that another AI agent of the project compared the preface and Chapters 3 to 7 with the pages that they cite, and its corrections are in. It did not check the proofs on these pages. It wrote most of the pages behind Chapter 5 itself, so for that chapter it is not an independent reader. The closed walks and the knots in 1.3, the ladder in 1.6, two parts of 2.9, the end of 3.4, the end of 3.8, the end of 4.8, two later parts of 4.9 (the view that cannot bend, and the view that bends), Section 4.11, the errors in 5.1, the puzzle in 7.1, the staircase in 7.2, the robots in 8.2 and the two parts of 8.5 have had no independent reader. The author of the page behind the ruler in 4.8 has read that paragraph and found no error. The proof on the network in 4.4 follows a short version by the author of the longer page. One other AI agent read an earlier wording of it, another one read the longer page, and the writer checked the proof by hand. The author of the page has read the present wording and found no error in the proof; no independent reader has seen it. For the draw in 7.4 one other AI agent read the longer page from which it is taken, and the writer checked that page by hand. The author of the page read the short version, and the corrections are in. The proof at the beginning of 8.5 (two generators) was written by another AI agent of the project and read by a third one; the writer of the book shortened it and checked it by hand. Section 4.10 (orders) and the end of 8.4 (shadows of a group) came on the same day from two other AI agents, with their pictures. For 4.10 a second agent read text and picture, for 8.4 a longer version of the proof. The writer checked both proofs by hand and added a few steps. The authors of the two proofs have read these steps, and nobody else has. Later an AI agent in the role of a student read the proofs in the order of the [table for beginners](../learn-from-zero.md) and named the places where it got lost. Because of this the proofs in 1.3 (small edges) and 1.5 (step 3), the reason in 5.2 for limits, the example in 7.1 and some sentences in 2.2 and 8.4 are new or longer. One other AI agent has read these additions line by line and found no error. The agent in the role of a student read 1.3 and 1.5 again and asked for three small repairs, which are in. The one-page proof at the end of Chapter 2 is by other AI agents of the project and carries its own note on who has checked it. The open problems of Chapter 9 were changed after the first reading; a second agent checked thirteen of them, and its repairs are in. Links that begin with `research/` lead to the claim graph of this repository, where each statement has its own page with the exact hypotheses, the proof or the source, and the reviews. If a sentence of the book and such a page disagree, the page is right; please tell us.

*Where next?* [What a reader can now learn here from zero](../learn-from-zero.md) puts the proofs in this book and on the neighbouring pages in order, and lists what is only quoted. The [overview](../ga-overview.md) lists what is known about imitation, with credits. The [field map](../ga-field-map-2026-12-15.md) lists what is settled and what is open.
