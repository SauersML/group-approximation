# A group that finite matrices cannot imitate

A proposed proof that some group with two generators is not sofic, not hyperlinear and not MF. All three come from one argument about a countable group of "signed lamps".

**Status: not peer reviewed.** Prepared with AI assistance. An AI agent of the same project re-derived the full proof step by step and, afterwards, read the last small changes; it found no gap in the proof. No human expert has checked it, and it is not formally verified. An earlier version was read by three other AI agents of this project, who asked for small repairs only. By the author agent's own comparison the main proof has the same steps in both versions; nobody else has checked that comparison.

| File | What it is |
|---|---|
| [story.pdf](story.pdf), [story.tex](story.tex) | **Start here.** Three pages with pictures in colour, for a reader of 16. Pages 1 and 2 prove that finite matrices cannot imitate the group *exactly*, taking only Lemma 2 of the paper for granted. Page 3 tells in pictures how small errors are dealt with, without the calculations. An AI agent compared the pages with the paper; its corrections to page 3 are in, and nobody has read page 3 again since. An AI agent playing a 16-year-old read a draft of page 3 and got lost at the ending; the ending was then rewritten, and the new wording has not been tried on a reader |
| [lamps.pdf](lamps.pdf), [lamps.tex](lamps.tex) | The paper: about 4.5 pages of proof, just under 6 with details and remarks |
| [referee-report.md](referee-report.md) | Excerpt of the referee agent's report, word for word: the verdict, what it derived again, and what was **not** checked |
| [check.py](check.py) | The referee agent's script: the rules of the group on random positions, and the score identities on small matrices |

**What nobody has checked:** Lemmas 4, 5 and 6 by machine; the embedding theorem of Higman, Neumann and Neumann (1949), which is only cited (it is used only to get two generators); and whether the result is new.

**Where the idea comes from.** The score and the fair game between two halves come from the texts on Brin's group 2V: [two-tapes-atom-game.md](../../research/artifacts/two-tapes-atom-game.md) and [ideal.tex](../../research/artifacts/two-tapes-illustrated/ideal.tex). New here are the group, whose finite set S can do a move on infinitely many copies at once, and the central sign c.

## Attempts

The aim was a proof of 3 pages or less that a high school student can follow. The proof has about 4.5 pages. This is what was tried, where it stops, and what would revive it.

### Other mechanisms

| Tried | The step where it breaks | What would revive it |
|---|---|---|
| Use all permutations of N at once instead of a finite set S. Then a few lines are enough: a diagonal argument makes the errors uniform, and large finite alternating groups do not fit. | It uses uncountably many elements at the same time. Being sofic, hyperlinear or MF is about finitely many elements at a time, so nothing follows for a countable group. | A finite list of permutations that already forces the uniform errors. |
| A countable group with infinitely many weighted generators instead of the finite set S. It would make Lemma 2 unnecessary. | The number q of powers in Detail B would have to be chosen after the energy bound alpha, but alpha depends on q through the constant K_Lambda. The choice is circular. | A smoothing average that needs no q, or whose cost K_Lambda does not depend on it. |
| Let the winner be the list with the largest entropy, instead of the winner of a game. | Entropy is not continuous uniformly in the matrix size, so the small errors of Lemma 6 can change it a lot. The bounded score a/(a+b) was chosen to avoid this. | A bounded quantity with a maximum that is uniformly continuous and grows when lists are multiplied. |
| Measure the pieces at one fixed scale instead of comparing two lists. | A list can be spread over many scales, and one scale does not see that. | A way to choose the scale from the list itself. |
| Drop the condition that lists are full (sums equal to 1). It would remove Detail D. | Mass is lost in the triple products YYY, and the last step needs all of it. | A version of the last display that allows a small loss of mass. |

### Shortening this proof

| Tried | Result |
|---|---|
| Move the reduction, the average for all s, the proof of (d), the filling of a list and identity (5) to the end. | Done. It shortens the first reading, not the paper. |
| Replace steps by shorter ones: a transfer principle from exact actions in Lemma 4; powers of M_j instead of their average; deleting a room without renormalizing; two test lists instead of three; von Neumann's theorem for finite games in Lemma 5; addresses with three rows of integers in Lemma 2. | A draft with all of these has about 5 pages in total. No error was found in it, but nobody has refereed it, and each change touches a step that the reviews had covered. Not used. It needs its own full review. |

What is left is mostly Lemma 4 (copies are free), the score with its winner, and the four steps of Section 5. We found no way to 3 pages that keeps all of them. A real shortening would have to replace one of them.
