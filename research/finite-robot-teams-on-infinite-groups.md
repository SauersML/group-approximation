---
rg: 2
id: finite-robot-teams-on-infinite-groups
kind: claim
title: "To visit every place of an infinite finitely generated group one needs exactly two finite-memory robots if the group is virtually cyclic, three if it is not but has an element of infinite order, and no finite team is enough if it is a torsion group, not even if the robots flip coins"
---

![Left: a single robot in a torsion group walks in a closed loop. Middle: three robots on two parallel lines carry a number, stored as a distance, from one line to the next. Right: a team with coins falls apart into clusters that never meet again](artifacts/ga-tarski/robots.svg)

**The picture.** A robot with finite memory walks on the map of an infinite group. In a *torsion* group (every element has finite order) it is trapped: sooner or later its route repeats a word `w`, and `w^n = 1`, so it walks in a loop for ever. What can a *team* do, finitely many robots that notice each other when they stand on the same place? And what if they may flip coins?

**The rules.** `G` is a group with a finite symmetric generating set `S`. In each step every robot moves from its place `g` to some `gs`, `s ∈ S ∪ {1}`, all at the same time. Its move and its new state depend on its own state and on the states of the robots that stand on the same place, and on nothing else. A team *without coins* is deterministic. In a team *with coins*, robots on the same place choose their moves and new states at random, with probabilities that depend only on their states; robots on different places choose independently. A team *visits* a place if some robot is there at some time. All robots of a team may have different programs, and they start at the same place.

**Known: teams without coins.** Gusev, Ivanov-Pogodaev and Kanel-Belov (Math. Notes 108 (2020), 671–678, arXiv:1812.00716) proved that a finite team can visit all places of a Cayley graph if and only if the group is finite or has an element of infinite order. In an infinite torsion group every team without coins stays in a finite region. So there Grigorchuk's group and the infinite free Burnside groups are alike. In the other infinite groups one robot with three pebbles is enough (they sketch the proof, following Andžāns); they also mention that for `Z^k`, `k ≥ 2`, fewer than three pebbles are not enough.

**Theorem 1 (how many robots).** Let `N(G)` be the smallest number of robots in a team without coins that visits every place of `G`. Then

| `G` | `N(G)` |
|---|---|
| finite | 1 |
| infinite, virtually cyclic | 2 |
| not virtually cyclic, with an element of infinite order | 3 |
| infinite torsion group | no finite number |

So there is nothing between three and infinity.

**Theorem 2 (coins do not help).** Let `G` be an infinite finitely generated torsion group. For every finite team with coins, the probability that the team ever visits the place `x` tends to 0 as `x` goes to infinity. Hence with probability 1 infinitely many places are never visited, and the expected proportion of visited places in the ball of radius `n` tends to 0.

Coins do change something: a robot that chooses every step at random gets arbitrarily far away with probability 1. So coins free the robots from the trap, but they still do not see everything. Together: *a finitely generated group has a finite team with coins for which the event "all places are visited" has positive probability if and only if it has a finite team without coins that visits all places, if and only if it is finite or has an element of infinite order.*

**Why it is so.** The memory of a team is bounded, except for one thing: the distances between the robots. If `g` has infinite order, two robots on the line `y, yg, yg^2, ...` can store a number `n` as their distance, and a third robot helps to calculate with it and to carry it along. That is a computer with unbounded memory, and it can be told to walk along all words, one after the other. In a torsion group there are no straight lines. A robot without coins cannot walk far, and a robot with coins that has walked far does not find its way back: in a torsion group balls grow faster than every polynomial (Gromov), so two random walkers that are far apart probably never meet. Therefore the team falls apart, with probability 1, into finitely many clusters that never meet again, and each cluster holds together for ever and moves like a single robot. Each of them is lost in the crowd of places.

**Paint does help.** Paint the places of an infinite torsion group with finitely many colours, in a suitable way, and let the robots see the colour of their place. Then *one* robot without coins that starts at 1 visits everything. Indeed, by Stallings' theorem the group has one end, and then there is a one-way infinite route from 1 through all places, each exactly once, in which consecutive places have distance at most 3 (section 5 of the proof). Let the colour of a place say how to go on. (Seward, Geom. Topol. 18 (2014), 179–210, found two-way infinite routes with steps of bounded length, for all infinite finitely generated groups with one or two ends.) So signposts help where team work and coins do not.

**Open.**

1. *A common coin.* What if all robots of the team hear the same coin, wherever they are? Then teams need not fall apart: in the torsion group `Z/2 ≀_X Γ`, where `Γ` is Grigorchuk's group and `X` the orbit of the ray `111...`, there are two robots with a common coin that with probability 1 meet infinitely often although their distance is unbounded (section 6 of the proof). They do not visit everything. Is there an infinite finitely generated torsion group in which a team with a common coin visits every place with probability 1?
2. *Two robots with coins.* On `Z` and `Z^2` one robot that walks at random visits every place with probability 1. Kondakova and Kanel-Belov (arXiv:1912.04701) show that one robot with coins and one pebble can do it on `Z^4`, but not on `Z^5`: on `Z^4` the robot walks at random in one plane until it is back at the pebble, then it carries the pebble one random step in another plane, and so on. The same program works if `G = QN` with subgroups `Q, N` that are virtually `Z` or `Z^2`, for example for the Heisenberg group. Can two robots with coins visit all of `Z^5`? Three can, by Theorem 1. For which groups are two enough?
3. *How far?* In a torsion group let `r(k,m)` be the largest distance from the start that a team without coins, with `k` robots and `m` states each, can reach. Upper bounds in terms of the orders of the elements follow from the paper of Gusev, Ivanov-Pogodaev and Kanel-Belov. Does the true growth of `r` distinguish Grigorchuk's group from a free Burnside group?
4. *Pebbles.* Is there a group that is not virtually cyclic in which one robot without coins and with only two pebbles visits every place? Natural candidates are the Baumslag–Solitar groups `⟨a,t | tat^{-1} = a^m⟩`, `m ≥ 2`: if the pebbles are at `y` and `ya^n`, then one step `t^{-1}` of both changes the number `n` to `mn`. (Not continued by us.)

**Earlier work.** For the grids `Z^d`, `d ≥ 2`, the number three in Theorem 1 is due to Emek, Langner, Stolz, Uitto and Wattenhofer (*How many ants does it take to find the food?*, Theoret. Comput. Sci. 608 (2015)) for `d = 2` and to Brandt, Portmann and Uitto (arXiv:2005.12623) for all `d`; if the robots do not move in step, four are needed (Brandt, Uitto and Wattenhofer, arXiv:1705.03834). Our three robots work in the same way as those of Brandt, Portmann and Uitto: the distance is a product of prime powers. They also treat grids in which every place has its own names for the directions, if one name can be followed without ever coming back; this is the closest earlier result to the general case of Theorem 1 that we know. Robots with coins on grids: Cohen, Emek, Louidor and Uitto (arXiv:1704.02380), Dobrev, Narayanan, Opatrny and Pankratov (arXiv:1902.03693); there the question is whether the expected time is finite; and Kondakova and Kanel-Belov (see question 2), for visits with probability 1. Robots that do not notice each other, used to define sets of configurations: Salo and Törmä (*Independent finite automata on Cayley graphs*, Nat. Comput. 16 (2017)), who also characterise the torsion groups. For finite graphs, traps for teams of automata go back to Rollik (1980), and Cook and Rackoff (1980) use periodicity in a similar way; automata on Cayley graphs were also studied by Garzon (thesis, Illinois 1984), which we have not seen.

We found no earlier statement of Theorem 1 for general groups, or about robots with coins on torsion groups (search of 2026-12-16; MathSciNet was not used, and we have not seen Andžāns' thesis of 1987 on deterministic and probabilistic automata in labyrinths).
