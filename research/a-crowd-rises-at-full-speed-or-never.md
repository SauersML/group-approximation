---
rg: 2
id: a-crowd-rises-at-full-speed-or-never
kind: claim
title: "A crowd over G x Z, one person at each place, in which only neighbours change places, rises in the long run at the full speed of one floor per round if the group G is not amenable, for every finite generating set, and cannot rise at all if G is amenable"
distinct_from:
  a-crowd-goes-up-in-five-rounds-or-never: "That is about going up one floor: when it is possible, and that 5 is the least number of rounds. This is about going up k floors for large k: the number of rounds is k plus something small."
---

**The question.** One person stands at each place of `G x Z`, the house with floors `n` in `Z` over the ground `G`. In a round, disjoint pairs of neighbours change places. If `G` is not amenable, everybody can go up one floor together, in 5 rounds at best (`a-crowd-goes-up-in-five-rounds-or-never`). How fast can the crowd rise in the long run? Since every person who goes up changes with one who goes down, one may expect a slow climb, and slower if `G` is nearly amenable.

**Definitions.** `S` is a finite symmetric generating set of `G` without 1. Neighbours of `(g,n)` are `(g,n+1)`, `(g,n-1)` and `(gs,n)`, `s` in `S`. Let `r(k)` be the least number of rounds whose product is `(g,n) -> (g,n+k)`, and infinity if there is none. Nobody moves by more than one place in a round, so `r(k) >= k`. The *speed* is the limit of `k/r(k)`. It exists, since `r(j+k) <= r(j) + r(k)`, and it is at most 1.

**Theorem.**

1. If `G` is not amenable, the speed is 1, for every `S`. If `G` is amenable, then `r(k)` is infinite for all `k >= 1`.
2. If `G` is not amenable, there are `c, C, delta > 0` that depend on `G` and `S` with

        k + c log k  <=  r(k)  <=  k + C k^(1 - delta)      for all k >= 2.

3. For the free group on two letters with its standard letters

        k + log_3 k - log_3 log_3 k  <=  r(k)  <=  k + C sqrt(k) log k      for all k >= 3.

4. Part 1 also holds for quantum circuits, with `q >= 2` levels at each place as in part 4 of `a-crowd-goes-up-in-five-rounds-or-never`. A round now consists of arbitrary gates on disjoint pairs of neighbours. The shift by `k` floors needs at least `k` rounds, `k + o(k)` are enough if `G` is not amenable, and no number is enough if `G` is amenable.

![Half of the people go down at every moment, and everybody goes up nearly all the time](../notes/crowd/full-speed.svg)

**The idea.** Look at one column during a ride. At every moment every second person in it goes down. And still every person goes up nearly all the time. How is this possible? Divide the people into many kinds, `2m` of them. One kind after the other has to go down. It is only one of `2m` kinds. Over a ground that is not amenable, a single kind can spread out by a bounded distance so that it fills half of all places, in all columns. All the others move together and fill the other half. Now this kind goes down, all others go up, for as long as we like, and then everybody goes home. When all kinds have had their turn, each person has gone down once and gone up `2m - 1` times. Spreading out and going home costs a number of rounds that does not depend on how long the ride is.

**What it says.**
- *There is nothing between "never" and "at full speed".* The speed does not tend to 0 when the edge expansion `h` of the ground does: it is 1 for every `h > 0`, and nobody moves for `h = 0`. What `h` decides is how long the climb must be before the speed is felt. Half of the full speed, `r(k) <= 2k`, is impossible for `k < 1/(8h) - 1/4`, and it is reached for some `k <= exp(C/h)`, where `C` depends only on the number of generators.
- *Amenability is a sharp border also for motion.* Followers of paradoxical decompositions will recognise the trick: a small part of the group is as large as the whole. Here it is used again and again, in time.

**Who can use this.**
- *Quantum cellular automata and reversible circuits.* On a line, a shift by `k` places is never a circuit of finite depth. Over a ground that is not amenable it is a circuit of depth `k + o(k)` made of swaps, and no circuit made of any gates on disjoint pairs of neighbours can do it in depth less than `k`. So the shift is as fast as the light cone allows.
- *Networks.* In the infinite network `G x Z` a full load can be moved in one direction at almost the speed of a single packet, with no free places at all. The proof seems to carry over to `X x Z` for every infinite graph `X` with bounded degree and positive edge expansion; we have not written this out. Over a finite network, also over a good expander, the load cannot rise at all.

**Open.**
- What is the true size of `r(k) - k`? For the free group it is between about `log k` and `sqrt(k) log k`.
- How long must the climb be, in terms of `h`, before half of the full speed is reached? The bounds above, `1/(8h)` and `exp(C/h)`, are far apart.

**Literature** (2026-12-16; three web searches, mostly excerpts). That a non-amenable group is, up to a bounded distance, the same as `m` copies of itself is classical (Tarski; Whyte, Duke Math. J. 99 (1999)). We found no statement on the speed of shifts over non-amenable groups. Corson (arXiv:2504.21496) studies the group of all permutations with bounded displacement on spaces like trees, without rounds. The literature on routing by changes of places is about finite graphs, for example Alon, Chung and Graham (SIAM J. Discrete Math. 7 (1994)).
