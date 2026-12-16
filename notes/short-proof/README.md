# A group that finite matrices cannot imitate

A proposed proof that an explicit finitely generated group of "signed lamps" is not sofic, not hyperlinear and not MF. All three come from one argument: two inequalities about one number contradict each other. Groups with none of the three properties were known before; new here are the group, and a proof for it. The sources are named at the end of the paper.

**Status: not peer reviewed.** Prepared with AI assistance. Three AI agents of the same project, started fresh, read the full text: one derived every line again, one followed only the quantifiers and constants, one compared definitions, citations and credits with the sources. None found a gap in the proof. They asked for small repairs, which are in, and then read every change of the first round. The last few edits, in their own wording, and the paragraph on the formal proof were not read again. No human expert has checked it, and the proof as written here is not formally verified. Lean proves that some group with two generators has none of the three properties. That proof has the same plan and goes another way in places. [lean.md](lean.md) compares the two, statement by statement.

| File | What it is |
|---|---|
| [story.pdf](story.pdf), [story.tex](story.tex) | **Start here.** Three pages with pictures in colour, for a reader of 16. Pages 1 and 2 prove that finite matrices cannot imitate the group *exactly*, taking only Lemma 2 of the paper for granted. Page 3 tells in pictures how small errors are dealt with, without the calculations. An AI agent compared the pages with the paper; its corrections to page 3 are in, and nobody has read page 3 again since. An AI agent playing a 16-year-old read a draft of page 3 and got lost at the ending; the ending was then rewritten, and the new wording has not been tried on a reader |
| [lamps.pdf](lamps.pdf), [lamps.tex](lamps.tex) | The paper: a little under nine pages of main text with three figures, then remarks, details with every remaining step, sources. 14 pages in all |
| [lean.md](lean.md) | Which statements of the paper are proved in Lean, under which name and in which file, and where the Lean proof takes another route |
| [referee-report.md](referee-report.md) | Excerpts of the three agents' reports, word for word: the verdicts, what they derived again, and what was **not** checked |
| [check.py](check.py) | A small test by the author agent: the moves of the rooms on random positions, and the inequality of Section 4 on lists of Pauli matrices |
| [shuffles-only.md](shuffles-only.md) | A variant of the **earlier, shorter version** (commit `c32d05113b`), not of the paper above: the same proof with shuffles only, without lamps and without a sign. It has its own status line. Its names and step numbers are those of that commit |

**What nobody has checked:** Lemmas 5, 6 and 7 by machine, as they are written here (Lean has versions of them for a group made of the same moves, see [lean.md](lean.md)), and the journal versions of three cited papers (their arXiv versions or publisher records were checked). The search for earlier work covers arXiv and the open web up to 15 December 2026; something may be missing.

**The earlier, shorter version** (six pages, limits instead of numbers) is in commit `c32d05113b`.

**Where the idea comes from.** The score and the fair game between two halves come from the texts on Brin's group 2V: [two-tapes-atom-game.md](../../research/artifacts/two-tapes-atom-game.md) and [ideal.tex](../../research/artifacts/two-tapes-illustrated/ideal.tex). The second of them also has earlier forms of several lemmas. New here are the group, whose finite set S can do a move on infinitely many copies at once, and the central sign c.

## Attempts

The first aim was a proof of 3 pages or less that a high school student can follow. The shortest version that was reviewed has about 4.5 pages (commit `c32d05113b`). The version here is longer on purpose: it is meant to be complete and exact. A proof with a different second half is being written (a fixed point in place of the game, and many hidden switches in place of one); it is not in this folder yet. Names of lemmas and details in the tables below are those of the shorter version. This is what was tried, where it stops, and what would revive it.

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
| Hide `x` only in products with two or three factors, `YxY` and `YY`, and leave `YYY` out. | The last step then gives only that `q_il q_ih v_l v_i v_h` is small, with the middle factor `v_i` in both numbers `q`. The sum of squares is a sum of `trace(R v R v)`, which can be 0 when `R` and `v` do not commute. With three factors the two numbers belong to separate edges, and the sum is `trace(Q^2)`, at least `trace(Q)^2`. |
| Put `x` into the triple products, `YYxY` and `YxYY`, and drop `YxY` and `YYY`. | The last sum becomes `trace(x Q x Q)` instead of `trace(Q^2)`. It has no lower bound: `x` can move the part where `Q` is large to where `Q` is small. It would also save nothing, since symmetry needs both products and `Y` is still needed. |

What is left is mostly the lemma that copies are free, the score with its winner, and the inequality for the hidden sign. We found no way to 3 pages that keeps all of them. A real shortening would have to replace one of them.

### A test with a young reader

An AI agent playing a 17-year-old who knows matrices but no group theory read the shorter version. It could check nearly everything up to the lemma that copies are free, believed rather than checked from the game on, and gave up in the last step. So the version here says what the game is before the formulas, says the aim before each calculation, and splits the last step off as a statement about matrices alone. Nobody has repeated the test on the new text.
