# How short is a list of equations that only infinity can solve?

2026-12-16. Names in `code` are pages in `research/`. The sister page [small-quantum-games.md](small-quantum-games.md) asks the same for yes/no questions, and [the-smallest-table.md](the-smallest-table.md) for multiplication tables.

## The picture

Put nine unknowns into a square.

```text
a  b  c        the product of each row is 1
d  e  f        the product of the first and of the second column is 1
g  h  i        the product of the last column is -1
```

With numbers `1` and `-1` this is impossible: multiply all rows and you get `1`, multiply all columns and you get `-1`. But let the unknowns be *matrices* with square 1, and ask only that the three unknowns in one line commute. Then there is a solution with 4 x 4 matrices. This is the magic square of Mermin and Peres. It can be played as a game, and two players who share entangled particles win it always.

So matrices can solve lists of equations that numbers cannot. **Is there a list that infinite matrices can solve, and finite ones cannot, not even nearly?** In 2020 Ji, Natarajan, Vidick, Wright and Yuen showed that games exist in which infinity wins and finite matrices do not. A list of equations of this kind was written down this autumn by Gao, Yu and Zhi. It has more than a million equations.

Here is one with **232 equations in 191 unknowns**.

## How the list works

Take six squares. Cut them into pieces and swap pieces of equal or different size. A swap done twice does nothing, so it is an unknown with square 1.

* **Seven pictures.** Each picture is a set of six pieces that do not overlap. Thirty short equations say that the swaps of these six pieces behave like the swaps of six cards. Only in the first picture do the six pieces fill the six squares. In the others a part stays empty.
* **Seventeen links.** To swap two pieces is to swap their left halves and their right halves. And swaps at different places commute.

Why is a link an equation of the same kind as in the magic square? Because

```text
swap = (swap of the left halves) · (swap of the right halves).
```

The two halves do not touch, so these three unknowns commute and their product is 1: exactly a line of the square above. (In the list both sides carry one more swap at another place, so that only unknowns from the pictures are needed.)

That is all, and it forces a whole infinite world: the group `2V` of Matthew Brin, in which each piece is as good as the whole. If you know how to swap six cards, and how a card is made of two smaller cards, you know everything about it.

Finite matrices cannot live in this world. If they satisfy these 227 equations nearly, then every swap is nearly the identity, on average over the space. This is a theorem of this project on `2V`.

* **One sign.** The last five equations are a magic square that has our first swap in its corner. They say that the first swap is *not* the identity.

In infinite dimension all 232 equations hold together. In finite dimension they cannot: whatever the size of the matrices, some equation, or the rule that its unknowns commute, fails by more than `10^-440` (`explicit-gap-for-linear-systems-from-2v`). That is a very small number, but it does not depend on the size.

## The game with three and four questions

The same list also gives a game with very few questions: three for one player and four for the other. How can seven questions ask for 232 equations? Alice and Bob share three dials, `I`, `K` and `L`. Each dial has 256 places. Like a particle, a dial has a *place* and a *motion*: you can read the one or the other, but not both.

![Table with three rows for Alice and four columns for Bob. Row 1 reads places and table entries, row 2 motions, row 3 mixtures. Column 4 holds three signs with product -1](three-by-four-table.svg)

The places say where to look. `I` and `K` name an equation, `L` names an unknown. Three tables hold the values of the unknowns, and every player reads only the entries at the places that they see. So one question, "read your dials and the entries there", asks for all 232 equations at once.

But the players could cheat: they could agree on one place for each dial, and then nearly nothing is tested. The rest of the table forbids this. Rows and columns together say that place and motion exclude each other equally for all three dials. The last column says by one minus sign that they do exclude each other. And a dial whose place and motion exclude each other must be found at every place.

## Two numbers

| How few | Known | Page |
|---|---|---|
| equations in a list that matrices solve and numbers do not | exactly 5 (Mermin's pentagram; the square has 6) | `lcs-with-at-most-five-equations-has-no-ru-gap` |
| equations in a list that infinity solves and matrices do not, not even nearly | at least 6, at most **225** (seven of the 232 are superfluous; we keep them for symmetry) | `linear-system-of-232-equations-separates-quantum-models` |
| different questions to the two players in a game that infinity always wins and matrices do not, not even nearly | with 2 for one player: impossible. With **3 and 4**: possible. With 3 and 3: impossible if the rules are linear modulo 2, otherwise open | `three-by-four-questions-capture-synchronous-games`, `three-by-three-linear-games-need-only-two-qubits` |

There is a price to pay. The list of 232 equations gives a game with 232 and 191 questions and at most 8 answers. The game with 3 and 4 questions made from it has about 17 million possible answers to each question (17,627,358 at most), except for one question with four answers.

## Compared with other lists

| Source | Equations | Unknowns | What it separates | Margin |
|---|---|---|---|---|
| Slofstra, arXiv:1703.08618 | 184 | 235 | limits of finite matrices from finite matrices | none: finite matrices come as near as you like |
| Gao, Yu, Zhi, arXiv:2610.10248 | 1,417,152 | 1,889,684 | infinite from finite | an explicit, very small number; proof checked in Lean |
| this page | 232 | 191 | infinite from finite | `10^-440` |
| this page, three unknowns in each equation as in the line before last | 414 | 379 | infinite from finite | `10^-440` |

The last two margins are errors in the equations. The margin in a game is another number. In the game where one player gets an equation and the other an unknown in it, all pairs equally likely, finite strategies lose with probability at least `10^-1771` (`matrix-gap-of-a-linear-system-bounds-its-game`). As a game with single yes/no answers and payments `1` and `-1` the second list has 2035 questions (`linear-systems-as-yes-no-games-with-unit-payments`). In the game with three and four questions, all twelve pairs equally likely, finite strategies lose with probability at least `10^-1880` (`explicit-gap-for-the-three-by-four-game-from-2v`).

## Open problems

1. **A list with fewer than 100 equations.** We made no serious effort to save equations. A first step: two of the seven pictures, 60 equations, only carry names from the first square to the second. One conjugation does the same and costs about four equations. We have not written this down.
2. **Three questions for each player.** The magic square is such a game, and it needs only 4 x 4 matrices. Is there a `3 x 3` game that needs infinity? If the rules are linear equations modulo 2, there is none: each such game that can be won at all is won with fixed answers or with the 4 x 4 matrices of the magic square, however long the answers are. So one has to look among rules that are not linear.
3. **A number for the margin** of the list of 232 equations. *Answered on the day this page was written:* `10^-440`, by a proof that counts how often each equation is used (`explicit-gap-for-linear-systems-from-2v`). The two games made from the list have numbers too, `10^-1771` and `10^-1880`. All of them are far too small to see.
4. **A short list with a margin that one can see,** say 1000 equations and 1/1000.
5. **Can six equations need infinity?** The lower bound comes from a complete list of the systems with at most five equations.

## Who can use this

* *People who write software for quantum bounds.* Here is a small test case with a known answer: each level of the usual hierarchy of semidefinite programs must return the value 1, and no finite strategy comes near it. ("Near" means the tiny margin above, so this is a test for exact methods and not for rounded numbers.)
* *Teachers.* The whole list fits on a few pages, and its rules can be explained with six squares of paper.
* *People who study equations in operators or groups.* The 227 equations without the sign are a presentation of `2V` by involutions in which each relation is a product of three or four commuting ones.
* *People who ask how simple an experiment could be* that tells infinite entanglement from finite entanglement, if there is infinite entanglement at all.

## How sure is this?

The proofs are by AI agents of this project, each read by another AI agent and by no outside expert. That matrices cannot imitate `2V` is also proved in Lean 4, without assumptions. The list itself and a program that builds and checks it are in [experiments/brin-2v-linear-system-2026-12-16](../../experiments/brin-2v-linear-system-2026-12-16/). We searched for smaller lists on the web, on arXiv and in this repository on 16 December 2026 and found none.
