# A dial between 0 and free

Every infinite group with `d` generators has a number between `0` and `d - 1`. It says, roughly, how close the group is to a free group. This page explains what the number counts, and why it can take every value below `d - 1`, even if every element of the group has finite order. The full proofs are elsewhere (links at the end).

![Top left: eight persons stand on one circle; each arrow is one walk along the word h; the rule h^8 = 1 fills this loop, and each of them pays at most 1/8. Top right: a dial from 0 to 1 for two kinds of roads, with the marks 0 for ab = ba, 1/3 for a^3 = b^3 = 1, 1/2 for a^4 = b^4 = 1, 3/4 for a^8 = b^8 = 1, and 1 for no rule. Bottom: a staircase of smaller and smaller steps comes down to the height x and never goes below it](a-dial-between-0-and-free.svg)

## The city

Think of a city with `n` persons and `d` kinds of one-way roads, called `a, b, ...`. Each person has exactly one road of each kind going out and one coming in, and may also walk a road backwards. One can walk from everybody to everybody.

A *rule* is a word such as `a^3` that must lead everybody back to the start. We also write `a^3 = 1`. (A rule such as `a a^(-1) = 1` is *trivial*: it holds in every city.) The rule `ab = ba` is another way to write `a b a^(-1) b^(-1) = 1`. The rules define a group: two words are the same element if the rules force them to be the same.

A city is not the group. It is a finite set of persons whom the group moves around. The group itself is an infinite city in which a word leads back only if the rules force it.

**Count the loops.** The city has `d n` roads. To connect everybody one needs `n - 1` of them. Each further road closes one more independent loop. So there are `d n - n + 1` independent loops, about `d - 1` per person when `n` is large. (Write down for each road how often a loop uses it, forwards minus backwards. Loops are *independent* if these lists of numbers are linearly independent.)

**Now let the rules fill loops.** Each rule gives one loop for every person who starts to walk it. Fill these loops, as if gluing in a disc. A loop that can be put together from filled ones counts as filled too, also if one has to walk it several times for this. The number is

    β = the number of independent loops that are not filled, per person,

in larger and larger cities in which short words lead back only if the rules force them to. For example, a city in which already `a^4` leads back obeys the rule `a^8 = 1`, but we do not count in it. As the cities grow, longer and longer words are tested.

For groups with finitely many rules that have such cities this is a theorem of Lück, extended by Farber. In general `β` is defined directly in the infinite city. It is called the first L2-Betti number.

## Three cities with two kinds of roads

| Rules | Independent loops filled | `β` |
|---|---|---|
| none (the free group) | none | `1` |
| `ab = ba` (the flat city, `n` squares on a torus) | all but two | `0` |
| `a^m = 1` and `b^m = 1` | `n/m` circles of each kind | `1 - 2/m` |

The first row is the largest possible value. In general it is `d - 1`, and only the free group on the `d` generators has it: each rule that is not trivial fills a fixed positive share of loops per person (Exercise 3).

The third row is the important one. There are `n` persons who can start to walk `a^m`. But the `m` persons on one circle all walk the same loop. So the rule fills only `n/m` loops. The same is true for a longer word `h`: **the `m` persons who reach each other by walking `h` again and again all start the same loop. So a rule `h^m = 1` costs each person at most `1/m`.**

## Why every setting below the top occurs

Let `x` be any number with `0 ≤ x < d - 1`. Start with the free group, at `d - 1`, and add one rule after the other, all of the form `h^m = 1`.

1. *The steps are small.* One rule `h^m = 1` costs at most about `1/m`, if `m` is large and `h` really needs `m` turns to come back. We can choose `m` as large as we like.
2. *The way leads down to 0.* A step can be smaller than `1/m`, since some loops may be filled already. So one has to show that enough rules bring the needle down as far as we like. They do: a suitable long list of rules takes away a fixed share of what is left, and then we repeat.
3. *We can stop.* Go down until the needle is above `x` by at most `1/2`, then by at most `1/4`, `1/8`, and so on, and never to `x` or below. After infinitely many rules the value is exactly `x`.

At the same time we can do other work with rules of this kind. For each element `f` in turn add a rule `f^m = 1`. In the end every element has finite order. We can even make the group *simple*: every further rule either changes nothing or makes everything equal to 1.

## Where the work is

- *Is the loss really only `1/m`?* The new rule needs new cities. In them the old rules could fill more loops per person than before, and we must show that they hardly do. We know how to do this if the group has finite cities of the right kind at every stage. That is why we use groups that act on spaces made of cubes. They stay of this kind after a rule `h^m = 1` for suitable large `m`; this is a theorem of Wise, and of Agol, Groves and Manning. For the simple groups we need it for every large `m`. For well chosen `h` this is proved in this repository.
- *Does the last step hold?* With infinitely many rules the number could jump at the end. It cannot jump down, by a theorem of Pichot. It does not jump up either: finitely many rules, looked at in a large enough finite piece of the infinite city, already prove that the needle is below `x + 1/2^k`, and we never change this piece again.
- *A warning.* With infinitely many rules, counting in finite cities can give a wrong number. If every element has finite order, then every loop in a finite city, walked often enough, is filled. So no finite city has a loop left, although `β` can be positive (Lück and Osin). And an infinite simple group has no finite city with more than one person. For such groups `β` must be defined in the infinite city.

## Who found what

That `β` exists and behaves in this way is due to Atiyah, Cheeger and Gromov, Lück, Gaboriau, and Pichot. Adding high powers to hyperbolic groups goes back to Gromov and Olshanskii, in the form used here to Osin and to Groves and Manning.

Osin found groups with `β` as near to `d - 1` as one likes in which every element has finite order. Lück and Osin found such groups in which finite cities can tell all elements apart. Osin and Thom found simple groups with `β` as near to `d - 1` as one likes; the trick that makes them simple is theirs. Gaboriau's groups show that every number occurs if one asks nothing else.

The exact values are proved in this repository. Each claim page names its proof:

- groups in which every element has finite order: [torsion groups](../research/torsion-groups-have-every-first-l2-betti-number.md)
- finite order, and finite cities can tell all elements apart: [residually finite torsion groups](../research/residually-finite-torsion-groups-take-every-value.md)
- finite order, and simple: [simple torsion groups](../research/simple-torsion-groups-have-every-l2-betti-number.md), with the theorem on [every large power](../research/every-large-power-keeps-cubulated-groups-cubulated.md)

Each of these proofs was read by an AI referee. No human expert has read them so far.

## Try it

1. Two kinds of roads with the rules `a^2 = 1` and `b^3 = 1`. Where does the needle stand? *Answer:* at `1 - 1/2 - 1/3 = 1/6`.
2. What happens with `a^2 = b^2 = 1`? *Answer:* the needle is at 0. A finite city is a ring on which `a` and `b` alternate. One loop is left, the walk around the ring, and `1/n` goes to 0.
3. Why can the needle never stand exactly at `d - 1` when there is a rule that is not trivial? *Answer:* take the shortest word that the rules force to lead back, not counting words in which a road is walked and at once walked back, such as `a a^(-1)`. Let `k` be its length. Its loop passes `k` different persons and meets fewer than `k^2` other such loops. So at least `n/k^2` of these loops have no person in common, and they are independent. So the rules fill at least `1/k^2` loops per person.
