# How to wire a slow ring into a fast network, and what can go wrong

**In one sentence: give each place of the ring one bridge to a random partner; then about 23 steps do what took millions, for a large ring one draw is almost always enough, and the worst kind of bad luck is a nest of bridges.**

![Left: eight places in a row on the ring, with four bridges drawn as arches, one inside the other. The first place is joined to the last, the second to the last but one, and so on. Right: a staircase. The number of steps that is exceeded is on the horizontal axis from 20 to 100, and the power q in the chance n to the minus q is on the vertical axis. It rises from 0 to 6.](wiring-a-ring.svg)

## The recipe

1. Take a ring with an even number `n` of places. A place can be a computer, a sensor, a person: anything that has two neighbours.
2. Write the numbers of the places on a list and shuffle it well.
3. Join the first with the second on the shuffled list, the third with the fourth, and so on. Now each place has one *bridge*. A bridge may join two neighbours on the ring; in a large ring this happens about once in each draw. Keep it: the two places then have two connections, and the walker takes each of them with chance 1/4.

A walker who stays with chance 1/4 and goes to each of the three neighbours with chance 1/4 now forgets the start quickly. We count the steps until the unevenness of the worst crowd has shrunk to about 37% (that is 1/e) of what it was. (Unevenness is the root mean square difference from the average.) For a bare ring with 48,000 places, where the walker stays with chance 1/2 and goes to each of the two neighbours with chance 1/4, these are 233 million steps. With the bridges it is about 22.8 for each large `n`, unless the draw is bad (see below). For this walker no network with three neighbours at each place can do better in the limit.

If you can pay only for few bridges, see [How few bridges are enough?](how-few-bridges.md)

## How likely is a bad draw?

The number 22.8 holds with a chance that tends to 1 when `n` grows. Here is how fast. "Of the order `n^(-2)`" means: between `c/n^2` and `C/n^2` for all large `n`, with fixed numbers `c` and `C`.

| the draw needs more than ... steps | chance, of the order | the smallest nest that can do it has ... places |
|---|---|---|
| 22.9 | n^(-1) | 4 |
| 24.4 | n^(-2) | 6 |
| 35.3 | n^(-3) | 8 |
| 50.8 | n^(-4) | 10 |
| 69.8 | n^(-5) | 12 |

Each row holds up to the next one. So the chance falls in steps, and a really slow draw is extremely rare. For more than `s` steps with large `s` the power grows like `0.79 sqrt(s)`; up to rounding it is about `0.79 sqrt(s) - 2`. Take a number well inside a row, for example 30 steps: for 10,000 places `n^(-2)` is one in a hundred million. (The theorem gives neither `C` nor the size from which on it holds. So this shows how fast the chance falls; it is not a bound for 10,000 places.) Near the start of a row the table is too good for such sizes. In the test below, two of three networks of 6,000 places with a nest of only 4 places needed slightly more than 24.4 steps, and such a nest has a chance of about `1/n`, not `1/n^2`.

**So for a large ring one draw is almost always enough.** If you want to be sure, take the matrix that has in row `i` and column `j` the number of connections between `i` and `j` (0, 1 or 2), and compute its second largest eigenvalue `w` (a standard routine can do this also for large networks); the number of steps is `-1/ln((1 + w)/4)`, with the natural logarithm. If it is bad, draw again.

## What a bad draw looks like

A *nest* is a row of places on the ring where the first is joined to the last, the second to the last but one, and so on, like brackets inside brackets. Walkers in a nest use their bridges and gain nothing: each bridge leads only to the mirror image of the place. So the nest is as slow as a piece of bare ring, and it can be left only at its two ends.

Other patterns can also keep walkers: for example, a few places in a row with several bridges among them. But among all patterns that are as likely, the nest is the slowest. That is the main step of the proof: we lay all patterns on lines, move the bridges together, and see that nothing beats the nest.

The chance is easy to see. That four given places in a row form a nest has the chance `1/((n-1)(n-3))`. There are `n` places where the nest can begin. So the chance is about `1/n`. Each further pair of places costs one more factor `n`.

## A test

We took 6,000 places, put in one nest by hand, and chose all other bridges at random, three times for each length.

| places in the nest | steps, three draws | predicted for large `n` |
|---|---|---|
| none | 22.18, 22.75, 22.68 | 22.8 |
| 4 | 24.42, 24.56, 24.29 | 24.4 |
| 6 | 35.49, 35.32, 35.18 | 35.2 |
| 8 | 50.63, 50.66, 50.57 | 50.7 |
| 12 | 91.91, 91.95, 91.99 | 92.2 |
| 20 | 214.21, 214.17, 214.14 | 215.0 |

## What can go wrong in practice

- **Partners that are not random.** If bridges join only places at a distance of at most `D` on the ring, the network stays slow: for `D` much smaller than `n` it needs at least about `n^2/(20 D^2)` steps, for each choice of the bridges. (Take the wave `cos(2 pi i/n)`: along a bridge it changes by at most `2 pi D/n`.)
- **A bad shuffle.** Sorting the places by a second number that depends on the first one is not a shuffle. Use a random number generator and a standard shuffle.
- **Bridges that fail.** If only some of the bridges work, the long pieces without a bridge decide: see [How few bridges are enough?](how-few-bridges.md)

## What is proved, and what is not

The [claim](../research/bad-draws-of-a-ring-with-random-bridges-are-nests.md) has the exact statement and the [proof](../research/bad-draws-of-a-ring-with-random-bridges-are-nests-proof.md). Both halves are proved there in full: each nest does this harm and has the chance above, and nothing worse happens more often. The second half uses the polynomial method of C.-F. Chen, J. Garza-Vargas, J. Tropp and R. van Handel ([arXiv:2405.16026](https://arxiv.org/abs/2405.16026)). For networks made of several random permutations they found such a staircase before. There the worst pattern is different: one place with several loops. That bad eigenvalues come only from small patterns was shown before by J. Friedman (2008) and by J. Friedman and D. Kohler (2019), for related random networks. That for a ring with bridges the worst pattern is a nest: for this we found no earlier statement.

Not answered: the numbers `c` and `C`, and how large `n` must be.

## Who checked it

Two independent AI readers checked the proof and this page by hand. The second one found the proof correct and asked for repairs on this page, which are made; nobody has read the page after them. They did not check the numbers of the test. No human expert has checked the page.
