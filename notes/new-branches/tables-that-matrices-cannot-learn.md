# Which multiplication tables can matrices learn?

2026-12-16. An invitation to a new question. The three theorems are proved in this project; one fresh AI agent has read each proof, and no human expert has. Names in `code` are pages in `research/`.

## The picture

Take a multiplication table and hide it. Somebody hands you three elements `x, y, z` and asks: is `xyz = 1`? You may prepare matrices `A_x, B_y, C_z` beforehand, and your answer is one number, the normalized trace `tr(A_x B_y C_z)`. It should be 1 for yes and 0 for no. Neural networks trained on finite groups were found to answer in this way ([Chughtai, Chan and Nanda](https://arxiv.org/abs/2302.03025), [Morwani and coauthors](https://arxiv.org/abs/2311.07568)).

There are two honest ways and one lazy way to be right.

- **Represent.** Find matrices that multiply like the group. If the group has them, this costs nothing extra, but the blocks may have to be large.
- **Mix.** Use many small blocks and average. Each is wrong, and the errors cancel. This works, but the entries must be larger.
- **Memorise.** Give every line of the table a small room of its own. This always works, for every table, and the entries must be very large.

So the interesting quantity here is not the size of the matrices. It is their **weight**: how large the numbers in the matrices have to be. The question of this page: *what does a table cost, if size is free?*

![Two multiplication tables with 60 rows and 60 columns, side by side. The table of the cyclic group is made of even stripes; weight 1 holds all of it. The table of A5 is a patchwork; weight 1 holds at most 59 percent of it.](two-tables.svg)

*Two tables of the same size. The shade shows the place of the product in the list of elements. On the left small weights are enough. On the right they are not, however many blocks of size 1 are averaged; more weight, or larger blocks, repair it.*

**What it means outside mathematics.** Two rules can have tables of exactly the same size, and yet one is cheap to store in a machine that works with sums and products and the other is expensive; for rules that come from a group, what counts is how well small matrices can imitate the group.

## The definition

The **weight** of a system of matrices is the largest value of `tr|M|^3` over all matrices `M` in it. The **price** `w(S)` of a finite set `S` in a group is the smallest weight with which matrices of any size answer every question about elements of `S` correctly (more exactly, the infimum). Some of the pages named below use the cube root of this number.

Why the third power? Three matrices are multiplied. For every power below 3 memorising becomes free in the limit, and the question is empty. For the third power the price of a table lies between 1 and the number of elements in `S`.

## What we can prove

**1. Weight 1 means imitation** (`matrix-scores-fit-a-group-iff-hyperlinear`). If matrices of weight 1 answer all questions with an error at most `e`, then unitary matrices that imitate the group can be read off from them, with an error of at most `14 e^(1/4)`. (So the bound speaks about good answers, with `e` below about `2.6e-5`.) The size does not enter, and it holds for every finite list of elements by itself. So a countable group can be answered at weight 1, as well as we like on every finite set, exactly if it is *hyperlinear*. We know since 2026 that some groups are not. For such a group some finite list of questions has an **error floor**: no size of the matrices gets below it.

**2. Small blocks cannot be replaced by many blocks** (`quasirandom-groups-need-large-matrix-blocks`). Let `G` be a finite group with `n` elements, and let `D` be the smallest dimension of a nontrivial irreducible representation. Average over as many blocks of size `k` as you like, with weight `w`. Then some answer is wrong by at least

    (1 - q)/2,     q = (n/(n-1)) w (k/D)^(1/2).

Exact answers cost at least about `(D/k)^(1/2)`. Mixing the irreducible representations of `G` achieves `(2 d/k)^(1/2)`, where `d` is the largest dimension. Memorising costs `n`.

**Both together.** For a finite group the floor disappears when the blocks reach the size of the representations. A group without matrix imitation is the case in which no block size is ever enough. Then only weight helps.

**3. Perfect or guessing** (`imitation-by-matrices-is-perfect-or-guessing`). One can imitate a group without knowing anything about it: give every element a mixture of the identity and a random matrix. In this way products and traces are both wrong by at most 0.732 (the number is `3^(1/2) - 1`), for every group. Now let `G` be a group that contains a copy of its own square, such as Thompson's group `V` or Brin's group `2V`. *Then matrices imitate `G` perfectly in the limit, or no better than by guessing.* There is nothing in between, if all finite pieces of `G` are asked for the same quality. For any other group the same is true for all its powers `G, G x G, G x G x G, ...` taken together.

For networks this gives a floor with an absolute height. If a group that contains its square cannot be imitated perfectly, then it has a finite list of questions on which weight 1 leaves an error above `9 * 10^(-6)`, at every size. The number is the same for all these groups, and `2V` is one of them. An older proof by way of the *lamplighter group*, with a copy of `G` in each of infinitely many rooms and a shift of the rooms, gives a smaller number, but it says more: there a rough imitation is always close to an honest representation (`fixed-quality-suffices-for-lamplighter-groups`).

## The floor can be seen

For blocks of size 1 the best average over any number of blocks is as good as the best single block, because the table is symmetric. So the floor for *every* width can be found by a small search over three functions on `G`. The number `q` is the part of the table that weight 1 can capture; the rest is the floor, in the mean over all questions.

| Group | elements | D | q, theorem: at most | q, best found | the best functions live in | q, best found with real numbers | live in |
|---|---|---|---|---|---|---|---|
| cyclic, order 60 | 60 | 1 | 1.017 | 1.017 | characters | 1.017 | |
| `A_5` | 60 | 3 | 0.587 | 0.551 | dimension 3 | 0.524 | dimension 3 |
| `PSL_2(7)` | 168 | 3 | 0.581 | 0.534 | dimension 3 (98 %) | 0.389 | dimension 6 |
| `A_6` | 360 | 5 | 0.449 | 0.433 | dimension 5 | 0.422 | dimension 5 |
| `PSL_2(11)` | 660 | 5 | 0.448 | 0.409 | dimension 5 (95 %) | 0.290 | dimension 10 |

Compare the first two rows, the two tables of the picture. The cyclic one can be answered perfectly at weight 1. For `A_5` at least 41 % of the table stays out of reach at every width. (The value 1.017 is `n/(n-1)`: the characters overshoot by the constant part.) The theorem is close to the truth: the search finds between 91 % and 96 % of its bound.

Real numbers do worse where the smallest representations are not real. In `PSL_2(7)` and `PSL_2(11)` the best real functions leave them aside and use an irreducible representation that can be written with real numbers, of the smallest dimension in which there is one.

The search climbs from random starts, so the numbers are what was found, not proved maxima. Program and output: `research/artifacts/matrix-scores/`.

## Four open problems

1. **A number.** Find an explicit group and a list of at most 1000 elements for which weight 1 leaves an error of at least 1/100 at every size (`matrix-networks-have-an-error-floor`). *What we have:* a list and a number, but the number is tiny. An explicit list of 374 elements of Brin's group `2V` has an error above `10^(-1773)` at every size (`list-of-374-elements-has-an-explicit-floor`). There is a shorter list without a number. Take the 134 elements of Brin's group `2V` that occur in a certain table with 144 cells (`smallest-table-only-nonsofic-groups-fill`), their inverses and 1 included. They have an error floor (`list-of-134-elements-has-an-error-floor`), but the proof passes to a limit and does not say how high it is. And we have a number without a list: some finite list in the same group has a floor above `9 * 10^(-6)`, but we cannot bound its length (`imitation-by-matrices-is-perfect-or-guessing`). Wanted is a short list with a number that one can see.
2. **Can the price be unbounded?** Is there a finitely generated group for which `w` tends to infinity along the balls (`memorising-price-tends-to-infinity-for-some-group`)? *A way in:* tensor products show `w(S x S') <= w(S) w(S')`. If for one finite set `S` in one group `G` the prices of `S, S x S, S x S x S, ...` are unbounded, the answer is yes, because all powers of `G` lie together in one finitely generated group. For a group that is not hyperlinear, some `S` has `w(S) > 1`. Does repeating the question multiply the price?
3. **Is memorising ever the best way?** Is there a group for which the price of balls grows like a power of the number of elements (`memorising-price-grows-like-a-power-for-some-group`)?
4. **Is a fixed quality enough for every group?** Is there a number `c > 0` such that a group is hyperlinear as soon as each of its finite subsets has unitary matrices with products and traces right up to `c`? *What we have:* for groups that contain a copy of their own square every `c` below `3^(1/2) - 1 = 0.732...` works, and this number itself does not (theorem 3). *Where it is open:* groups without such copies, above all central extensions with a small defect. Deligne's extension of `Sp(4,Z)` is imitated up to 0.36, much better than by guessing, and nobody knows whether it is hyperlinear; so no `c >= 0.36` can be proved without settling this group (`small-central-extensions-have-a-fixed-quality`). *A neighbour that is solved:* for an explicit group with fifteen generators and a central sign `c`, the best largest product error of matrices with `c = -1` is known exactly, and random matrices reach it (`central-powers-are-imitated-no-better-than-at-random`). *A way in:* look for a group that is not hyperlinear but is imitated better than by guessing. It cannot contain all direct powers of one group that is not hyperlinear.

## Who could use it

- *Machine learning.* The theorem on blocks says which width cannot replace which structure, and gives a number that one can measure in a trained network.
- *Group theory.* The price is a number for each finite piece of a group, also for groups without matrix models. "Not hyperlinear" is a yes or no; the price asks how much.
- *Quantum information.* Problem 2 is a relative of parallel repetition: does playing many copies of a game at once make it harder at the expected rate?

## What was known

- The inequality behind theorem 2 is due to Gowers (*Quasirandom groups*, 2008) and Babai, Nikolov and Pyber (2008).
- Exact answers with one large block for finite tables, and with another cost: Huh ([arXiv:2402.17002](https://arxiv.org/abs/2402.17002)), and Huh, Horesh and Jeong ([arXiv:2511.23152](https://arxiv.org/abs/2511.23152)), who show that the cheapest answer is the regular representation, and that a table that is not a group table costs more.
- For blocks of size 1, a related cost and certain groups, Morwani and coauthors compute the exact optimum.
- How large must unitary matrices be to imitate a finite piece of a group with a given error? This is the hyperlinear profile of Slofstra and Vidick ([arXiv:1711.10676](https://arxiv.org/abs/1711.10676)). There the weight is fixed and the size is counted. Here it is the other way round.
- Groups that are not hyperlinear: `lamp-rooms-group-has-no-matrix-imitation`, and Fournier-Facio's appendix to Sauer and Schesler ([arXiv:2610.09524](https://arxiv.org/abs/2610.09524)).
- We found no earlier definition of the price, and no version of theorem 1 with errors or for infinite groups (web search and this repository, 16 December 2026). A few searches prove no priority.
