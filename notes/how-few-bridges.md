# How few bridges are enough?

**In one sentence: if you can add only a few bridges to a long ring, do not spread their ends evenly; put them in groups of three neighbouring places, space the groups evenly, and choose the partners at random. With many bridges and long distances between them this is about four times as fast.**

![Left: a ring with 24 bridge ends, evenly spaced. Middle: the same number of ends in eight groups of three. Right: three bars. With evenly spaced ends the network is as slow as a bare ring of 12 m places, with groups of three as one of 6 m places, and no design is better than one of 4 m places.](how-few-bridges.svg)

## The question

A ring is a cheap network, but a slow one: news walks along it step by step. A *bridge* joins two places directly. If each place has a bridge to a random partner, the ring becomes one of the fastest networks with three neighbours at each place ([rings and sheets](rings-and-sheets.md)); how to do it, and what can go wrong, is on the page [How to wire a slow ring into a fast network](wiring-a-ring.md). But bridges cost money. What can one do with few?

We measure speed with a random walker. In each step the walker stays with chance 1/4, goes left or right on the ring with chance 1/4 each, and takes the bridge with chance 1/4 (they stay if there is none). A crowd of walkers that starts unevenly becomes even. We count the steps until the unevenness of the worst crowd has shrunk to about 37% (that is 1/e) of what it was. (Unevenness is the root mean square difference from the average. If all walkers start at one place, it takes longer until no place has clearly more than its fair share: by a factor that grows like `log B`, which we do not prove here.)

There are `n` places and `B` bridges, so `2B` ends, at most one at each place. Let `m = n/(2B)`. So one place in `m` has a bridge.

## The answer

For many bridges and large `m`, and with probability close to 1 where something is random:

| where the ends are | as slow as a bare ring of | steps, about |
|---|---|---|
| evenly spaced, random partners | `12 m` places | `14.6 m^2` |
| evenly spaced groups of three neighbours, random partners | `6 m` places | `3.6 m^2` |
| the best that any design can reach | `4 m` places | `1.6 m^2` |
| random places | at least `2 m log(2B)` places | at least `0.4 (m log(2B))^2` |

- **The number of steps does not grow with the length of the ring**, as long as one place in `m` has a bridge and the ends are well placed. It grows like the square of `m`: half as many bridges, four times as many steps.
- **Random places are a bad choice.** By chance there are long pieces without any bridge, and the walkers there need long to get out. The longest pieces have about `m log(2B)` places. (`log` is the natural logarithm.)
- **No choice of partners helps evenly spaced ends.** Random partners are already as good as any other, in the limit.
- **One can come as near to the best value as one likes** with ends in pairs and a few groups of three, if the bridges join them in the right pattern. In the limit it is 9 times as fast as even spacing. But it needs very many bridges and a very large `m`. In the test below groups of three are still better, and they need no plan for the partners.

## Why groups are better

Think of the walkers in a long piece without bridges. The time to leave it grows with the square of its length. So one would like short pieces, and even spacing makes the longest piece as short as possible.

But the ends have a second task: they must pass the walkers on to the rest of the network. A single end between two long pieces does this badly. A walker who crosses the bridge lands at a single end, between two long pieces again. For large `m` the two ends of a bridge act like one place with four long arms.

In a group of three, a walker who arrives can go on at once: over a neighbour to another bridge, and to another group. The groups and the bridges together are a fast network of their own, in which walkers spread long before they get across a long piece. So all long pieces are filled from both sides at the same level. The pieces are three times as long, but each of them is as slow as a bare ring of only twice its length. That is `2 x 3m = 6m`. With even spacing a piece of length `m` is as slow as a ring of 12 times its length.

For pairs the pieces are even shorter, `2m`. But pairs and bridges alone form long chains, not a fast network: each pair has only two bridges. A few groups of three join the chains into a fast network.

## Exact numbers for small m

For evenly spaced ends and many bridges the limit can be computed for each `m`. The angle `h` is the solution between 0 and `pi/m` of

    2 cos(m h) + s = min over x >= 0 of ( 2 sqrt(1 + x^2) + sqrt(s^2 + x^2) - x ),     s = sin(m h)/sin(h),

and in each step the unevenness of the worst crowd is multiplied by `(1 + cos h)/2` (the second largest eigenvalue of the walk). For small `h` this gives about `4/h^2` steps. A bare ring of `N` places has `h = 2 pi/N`.

| one place in ... has a bridge | steps |
|---|---|
| 1 | 23 |
| 2 | 76 |
| 5 | 412 |
| 10 | 1,600 |
| 100 | 146,900 |

## A test

48,000 places and 240 bridges, so `m = 100`. The table shows the steps for three random choices for each design, rounded to hundreds.

| design | steps |
|---|---|
| no bridges | about 233 million |
| evenly spaced ends, random partners | 139,400 to 157,400 |
| pairs, random partners | 80,500 to 88,900 |
| groups of three, random partners | 42,500 to 44,500 |
| 40 groups of three and 180 pairs, joined by plan | 49,500 to 58,100 |
| random places, random partners | 227,500 to 275,200 |
| no design is faster than | 15,900 |

Groups of three are more than 3 times as fast as even spacing here, and more than 5 times as fast as random places. The values for groups are still away from what the limits would give (about 36,000 for groups of three, 19,100 for the mixture of threes and pairs), since neither 240 nor `m = 100` is very large. We computed the eigenvalue from a matrix for the bridge ends only, by the lemma in the proof.

## On a sheet it is the other way round

Take a sheet of squared paper in the place of the ring: each place has four neighbours, and opposite sides are glued. Again we may add `B` bridges. Let there be one bridge end for `m^2` places, so evenly spaced ends have the distance `m`. A walker now takes each edge at its place once per unit of time, on average; this is another clock than the steps above. How fast does the unevenness shrink? A rate `r` means that after the time `1/r` the unevenness of the worst crowd has shrunk to about 37%. `log` is the natural logarithm.

| where the ends are | the unevenness shrinks at the rate, about |
|---|---|
| single ends, evenly spaced, random partners | `3.14/(m^2 log m)` |
| groups of three, evenly spaced, random partners | `2.09/(m^2 log m)` |
| the best that any placement can reach | `3.14/(m^2 log m)` |

So on a sheet groups of three are a mistake: they are 1.5 times slower than single ends. And no choice of bridges is faster than single ends, evenly spaced, with random partners. This holds in the limit of large `m` and many more bridges than `log m`.

The reason is that walkers on a sheet can walk around an end without noticing it. On a ring nobody gets past an end without stepping on it, so finding an end is easy, and with single ends passing walkers on is the bottleneck. On a sheet finding an end is the bottleneck. Three ends side by side are hardly easier to find than one, and there are only a third as many spots to find. A group passes walkers on better, but this wins back only a factor 2.

The exact statement is in this [claim](../research/in-the-plane-even-spacing-of-few-bridges-is-best.md), with its [proof](../research/in-the-plane-even-spacing-of-few-bridges-is-best-proof.md). The main step of the proof looks at the sheet around the ends as a tree of electrical resistors and shows that ends that are close to each other take current away from each other. One independent AI reader checked it by hand; no human expert has checked it.

## What is proved, and what is not

The [claim](../research/few-bridges-on-a-ring-best-in-groups-of-three-or-two.md) has the exact statements and the [proof](../research/few-bridges-on-a-ring-best-in-groups-of-three-or-two-proof.md). For all `n` and `B`, no design is faster than a bare ring of `n/(floor(B/2) + 1)` places; for many bridges this is about `4 m`. This bound is due to J. Perez and J. Shen (December 2026), who also show that it is sharp for a *fixed* number of added edges on a growing ring, where many edges may end at one place. The other statements are limits, for `B` growing without bound; those in the first table also need `m` growing without bound. The numbers in the test are computed, not proved.

Not answered: the best design for a given small `m`; how fast the limits are reached; other kinds of walkers.

## What was known

That a few random shortcuts make a ring a "small world" is famous (D. Watts and S. Strogatz 1998; M. Newman and D. Watts 1999). B. Bollobas and F. Chung (1988) studied the diameter of a ring with a random perfect matching. L. Addario-Berry and T. Lei ([arXiv:1201.3795](https://arxiv.org/abs/1201.3795)) found the order of the mixing time for shortcuts at random places. J. Perez and J. Shen: [arXiv:2612.13631](https://arxiv.org/abs/2612.13631). In a few searches we found no earlier statement of the comparison between even spacing and groups.

## Who checked it

One independent AI reader checked the proofs and this page by hand and asked for small repairs, which are made; the repaired text and the numbers of the test were not checked again. No human expert has checked the page.
