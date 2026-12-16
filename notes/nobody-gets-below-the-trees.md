# Nobody gets below the trees

An infinite group with finitely many generators can be drawn as a network of places and roads that looks the same from every place. This page is about four questions on such networks, one number that gives a lower bound in all four, and the networks that are lowest each time: the trees.

## One number for each group

To draw a group, choose finitely many elements that generate it, the *generators*. The places are the elements of the group, and from each place one road leads out for each generator and one for its inverse. (If a generator is its own inverse, the two are the same road.) Other generators give another network for the same group. So a number that one reads off the network usually says something about the drawing, not only about the group.

Here is one that does not. Take a large piece of the network. Keep just enough roads that the piece stays connected but has no closed loop; choose among all ways to do this with equal chance. Then let the piece grow. What remains is a random forest. Count its roads at one place. **On average there are `2 + 2b` of them, whatever the generators are.** The number `b` belongs to the group. It is called the *first L2-Betti number*.

| Group | `b` | Roads per place in the forest |
|---|---|---|
| the flat grid `Z²` | 0 | 2 |
| `Z/2 * Z/3`, triangles joined by bridges | 1/6 | 2⅓ |
| the free group with two free generators, a tree with four roads at each place | 1 | 4 |
| the fundamental group of the surface of genus 2 (two holes) | 2 | 6 |

(`*` is the free product: the two groups are put together without any new relation.) You can check the second row: in each triangle one road of three must go, so each place loses 2/3 of a road on average, and 3 - 2/3 = 2⅓.

## Four questions

1. **Coins.** Every place holds one coin and may pass it on to a neighbour, or keep it. How many coins can *everybody* have in the end? In a finite world the answer is one. In an infinite world it can be more.
2. **Ways out.** Take any finite region. How many roads lead out of it, for each place inside?
3. **Growth.** How fast does the number of places within `n` steps grow? The *growth rate* is the factor from one step to the next, in the long run.
4. **Getting lost.** A walker crosses each road at rate 1. How fast does the chance to be back at home fall? It falls about like `e^{-ct}` with the time `t`; the number `c` is the rate of getting lost. More roads make the walker faster.

For each of them there is a lower bound that depends on `b` alone. It holds for all generators at once. And for each of them one can say who reaches it.

| Question | At least | Who reaches it, if `b > 0` |
|---|---|---|
| coins, one step | `1 + 2b` | amenable islands joined by bridges |
| coins, passed on over up to `r ≥ 2` steps | `(1 + 2b)^r` | only trees |
| ways out for each place | `2b` | amenable islands joined by bridges |
| growth rate | `1 + 2b` | only trees |
| rate of getting lost | `(√(1+2b) - 1)²` | only trees |

(Islands and bridges are explained below. Two more remarks. For coins the table speaks about a number that need not be whole: how small the quotient "places within `r` steps of a region, divided by places in the region" can become. What everybody can really have is this number, rounded down. And for coins and ways out "reaches" means: in the limit, with better and better regions. No single finite region has as few as `2b` ways out for each place.)

For the tree with four roads at each place `b = 1`. Everybody can have 3 coins after one step and 9 after two, large regions can have hardly more than 2 ways out for each place, the growth rate is 3, and the rate of getting lost is `(√3 - 1)² = 0.54`.

![In a tree every place passes its coin two steps towards the root; the marked place receives nine coins](../research/artifacts/ga-tarski/coins.svg)

**Why trees?** Here is the whole proof for ways out. Take a region with `n` places. On average `(2 + 2b)n` ends of forest roads are at these places. A forest has fewer than `n` roads inside the region, and they use up fewer than `2n` ends. So more than `2bn` ends belong to roads that lead out. If the network has a loop, the forest must leave out some road of it, and this road is wasted in the count. In the rows with "only trees" one can prove that the waste is always felt.

## Islands joined by bridges

One step does not feel every loop. A network is called *amenable* if it has regions with hardly any ways out, in proportion to their size. The flat grid is amenable (take large squares), and so is every finite network (take all of it).

![The network of Z/2 * Z/3: triangles joined by bridges. Four blue triangles have 12 places and only 6 ways out](../research/artifacts/ga-l2/islands.svg)

In this picture the islands are triangles. The four blue ones have 12 places and 6 ways out. In general `k` triangles that hang together have `3k` places and `k + 2` ways out. So with more and more triangles the number for each place comes down to `2b = 1/3`, although there are loops. This is the only way to do it: *if the bound for one step is exact, the network consists of amenable islands joined by bridges, and if one shrinks every island to a point, a tree remains.* Two steps are enough to feel the loops inside the islands. In one sentence: **one step sees islands, two steps see only trees.**

## Generators are like vectors

Can one come close to a bound without reaching it, with other groups or with clever sets of generators? For getting lost the answer is no, for every group with `b > 0`. For ways out it can be yes: some groups come as close to `2b` as one likes and never reach it.

The rest of this section is about growth. It is about groups that are *torsion-free* (only 1 has finite order) and satisfy the *strong Atiyah conjecture*, which says that a certain kind of dimension is always a whole number. This is known for many groups, for example for surface groups and for all torsion-free groups with one defining relation. Then `b` is a whole number; let it be at least 1. For these groups the growth rate cannot come close to its bound without reaching it. The reason is a surprise: their generators follow the same rules as vectors.

Some sets of generators are *independent*, others are not. (The exact page says in which sense; it is more than "they generate a free group".) The largest independent sets always have `b + 1` elements, like the bases of a vector space. Independent generators generate a free group, so a tree. And if the generators fall into two parts that do not depend on each other at all, then the group itself falls into these two parts: it is their free product.

With these rules one can go through all the cases. Here is the result for `b = 1`:

![A line of numbers from 1 to 5. Growth rates below 3 are impossible, and so are those between 3 and 3.83. Marked are 3, 3.83, 4 and 4.24](../research/artifacts/ga-l2/gap.svg)

The growth rate is 3, or it is at least `1 + 2√2 = 3.83`. Among these groups only the free group with two free generators `a, b` reaches the two numbers: 3 with `a, b`, and 3.83 with `a, a², b`. Nothing lies between them. (The grey points are only two more examples.) For every whole number `b ≥ 1` it is the same: after `1 + 2b` the next possible growth rate is `b + √(b² + 6b + 1)`. The condition matters: `Z/2 * Z/4 * Z/4` has elements of finite order, `b = 1` and growth rate 3.56.

For groups with `b > 0` that have elements of finite order there is also a gap for growth, if the conjecture holds and the orders of the finite subgroups are bounded. In general we do not know its true size. (For `Z/2 * Z/3` it is known, see the first question at the end.)

## Random elements are like random vectors

Three random vectors in space do not lie in a common plane. The groups of the last section behave in the same way. Let `b + 1` walkers start at home, and let each of them walk at random, without looking at the others. After a long time their places are almost certainly independent, so they are free generators of a subgroup. The chance that they are not independent at time `t` is at most `(b + 1)e^{-κt}`. Here `κ` depends on `b` only and not on the generators: it is `(√3 - 1)² = 0.54` for `b = 1` and `2 - 2/(2b-1)` for larger `b`. For the surface of genus 2 and three walkers the chance is at most `3e^{-4t/3}`.

And if they are not independent, what has happened? A *subgroup* is a part of the group that one cannot leave by multiplying and inverting its elements. In the free group with `R` free generators, `R` walkers are not independent exactly when all of them are in a common subgroup that needs fewer than `R` generators. One way is that one walker is back at home: then the places of the others are enough to generate such a subgroup. For this case there is an exact answer. If the walkers move in continuous time, as in question 4, then after a long time this is the only likely cause: one of them is just back at home. Now let each walker make the same large even number of steps instead. Then this is still the likely cause for up to 14 generators. **From 15 generators on it is another one:** nobody is at home, but all walkers are in a common subgroup that needs only `R - 1` generators. The simplest way to get there is that no walker ever uses the last generator. In each step this has the chance `(1 - 1/R)^R`, which is about `1/e` for every large `R`. Short trips over the last generator and back are allowed, too, and they make the chance a little larger. The way home, however, becomes harder with every new generator, and from 15 generators on it is the harder one. (Without the short trips this would be so only from 16 on.)

## Who found what

- The average `2 + 2b` of the forest is due to Lyons, after work of Benjamini, Lyons, Peres and Schramm. The bounds for growth, for ways out and for one step of the coins (and so for many steps) are due to Lyons, Pichot and Vassout. That such coin games are a question about regions is classical (Tarski, Følner, Gromov); Deuber, Simonovits and Sós used it in the form we need.
- For random walks Kesten (1959) knew the two extreme cases, trees and amenable groups. The connection between ways out and getting lost is Cheeger's inequality; we use Mohar's form of it.
- Peterson and Thom proved that independent generators are free, and they have the main argument for the splitting. For free groups Koubi showed who has the smallest growth rate. Fujiwara, Kim and Tanaka found the second smallest and who has it; for two generators Nyberg Brodda found the value independently. An estimate of Fujiwara, Kim and Tanaka is also a main step in our gap for growth. For each hyperbolic group alone a gap was known (Fujiwara and Sela), without a formula, and for surface groups Fujiwara, Kim and Tanaka have a better bound than ours.
- That random elements generate free groups is known for many groups, for example, apart from simple exceptions, for linear groups (Aoun) and for hyperbolic groups (Gilman, Miasnikov and Osin). Our proof uses a theorem of Jaikin-Zapirain on subgroups of free groups. For the exact answer in free groups we count words as Puder did.
- New in this project, as far as we could find out: who reaches the bounds when the group is not free, the bound for getting lost for all groups, the rules for generators in the form of vectors, the gap for growth with one formula for all torsion-free groups as above, and without a sharp formula for groups with torsion, the number `κ` for random elements, and the change of the cause at 15 generators. We searched the web, but did not use MathSciNet.

**How far to trust this page.** Every result of ours has a page with an exact version, linked below. The full proof is on a page with the same name and `-proof` at the end. (The number 3.56 is a short calculation of ours and is not there; it is `(3 + √17)/2`.) Proofs and pages were written and read by AI agents, not by human experts.

**Exact statements.**
[coins](../research/how-fast-a-group-can-make-everybody-rich.md) ·
[two steps, and growth](../research/enrichment-rate-betti-number-and-trees.md) ·
[one step, and ways out](../research/one-step-equality-bridges-and-amenable-islands.md) ·
[getting lost](../research/spectral-gap-from-the-first-l2-betti-number.md) ·
[generators like vectors](../research/matroid-of-generators-and-sharp-gaps.md) ·
[gaps with torsion](../research/growth-rates-jump-also-with-torsion.md) ·
[random elements](../research/random-elements-are-independent-like-vectors.md) ·
[why it fails, when it fails](../research/exact-rates-for-dependent-random-elements.md)

**Two questions for you.**

1. For `Z/2 * Z/3` no network is a tree, so the bound `1 + 2b = 4/3` is never reached. Let `a` (order 2) and `c` (order 3) be the generators in the picture. With them the growth rate is `√2 = 1.41`, and this is the smallest one (Mann). The second smallest is the golden ratio 1.62, for example with `a` and `ac`: Machì computed this rate, and the proof of Theorem 1 of [Bucher and Talambutsa](https://arxiv.org/abs/1209.4071) shows that nothing lies between the two. What is the third? The next one that we found is 1.70, the solution of `z³ = z² + 2`, with `c` and `ac`. But we tried only sets of two or three short generators.
2. If a torsion-free group as in "Generators are like vectors", with `b ≥ 1`, cannot be cut into free factors: is its growth rate always at least `2b + 3 - 2/(b+1)`? For surface groups Fujiwara, Kim and Tanaka proved it.
