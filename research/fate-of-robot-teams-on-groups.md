---
rg: 2
id: fate-of-robot-teams-on-groups
kind: claim
title: "In a group with solvable word problem a program can foretell whether a team of finite-memory robots ever stops, for teams of every size, exactly if every element has finite order; otherwise three robots are unpredictable, and two are predictable on Thompson's V, on hyperbolic groups and on groups of rational matrices, but not on Brin's 2V"
---

**The picture.** A robot with finite memory walks on the map of an infinite group. It cannot see far: it only notices other robots that stand on the same place. Somebody hands you the programs of a team, and you know the group well: you can decide which products of basic moves do nothing. Can you foretell whether the team will ever stop?

**The rules** are those of [finite-robot-teams-on-infinite-groups](finite-robot-teams-on-infinite-groups.md), for teams without coins. `G` is a group with a finite symmetric generating set `S`. At each tick every robot moves from its place `g` to some `gs`, `s ∈ S ∪ {1}`, all at the same time. Its move and its new state depend only on its own state and on the states of the robots on the same place. (Different robots may have different sets of states, so robots can recognise each other.) All robots start at `1`. One state is called *stop*; the team *stops* if some robot ever gets into it. The *fate of `k` robots on `G` can be foretold* if there is an algorithm that decides, for the programs of a team of `k` robots, whether the team stops. This does not depend on the choice of `S`.

**The chase problem** of `G`: given words `u, v, w` in the generators, is there an `n ≥ 0` with `u^n = w v^n` in `G`? (One runner starts at `1` and repeats `u`, another starts at `w` and repeats `v`. Are they ever at the same place at the same time?)

**Theorem 1.** Let `G` be a finitely generated group with solvable word problem.

- *One robot:* its fate can always be foretold.
- *Two robots:* their fate can be foretold if and only if the chase problem of `G` is solvable.
- *Three robots:* their fate can be foretold if and only if `G` is a torsion group, that is, every element has finite order. And if `G` is a torsion group, the fate of every finite team can be foretold.

So the smallest number of robots whose fate cannot be foretold is 2, 3 or "no number", and "no number" means exactly that `G` is a torsion group.

**Theorem 2.** The chase problem is

- solvable for finitely generated groups of matrices over the rational numbers (or over a number field), for hyperbolic groups, for groups whose co-word problem is context-free, such as Thompson's groups `F`, `T` and `V`, and for finitely generated subgroups and finite direct products of such groups;
- unsolvable for Brin's group `2V`, for `nV` with `n ≥ 2`, and also for a certain solvable (hence amenable, hence sofic) group with two generators and solvable word problem.

**What this says about groups that nothing finite can imitate.** Take infinite groups with solvable word problem, and call the smallest number of robots whose fate cannot be foretold the *number* of the group. The number of the group, and whether permutations of finite sets can imitate it (*sofic*), are independent. All six cases occur:

| number | *sofic* | *not sofic* |
|---|---|---|
| none (torsion groups) | Grigorchuk's group | `H/H^m` for a suitable hyperbolic group `H` and a suitable odd `m` |
| 3 | `Z`, `SL_n(Z)` with `n ≥ 2`, Thompson's `V` | a [hyperbolic group that is not sofic](nonsofic-hyperbolic-group.md) |
| 2 | the solvable group in Theorem 2 | Brin's [`2V`](brin-2v-trivial-maps-to-matrix-ideal-quotients.md) |

(That `V` is sofic and that some hyperbolic groups are not are results of others, from unrefereed preprints; see [thompson-v-is-sofic](thompson-v-is-sofic.md) and the page linked in the table. That `2V` is not sofic is a result of this repository. For `H/H^m` see section 6 of the proof. The theorems above do not use any of this.) So the robots do not recognise groups without finite models. They measure something else, and they still work where finite models are gone.

**Robots see everything exactly where nobody can foresee them.** By Theorem 1 of the robots page, some finite team visits every place of an infinite finitely generated `G` if and only if `G` is not a torsion group. So for infinite `G` with solvable word problem: *some finite team can explore the whole group if and only if no program can foretell the fate of all teams.*

**Why.** The memory of a team is bounded, except for the distances between its robots. Two robots can store a number `n` as a distance, but they lose it as soon as they meet again. So they can only ask one question at a time: "shall we meet?" That is the chase problem. A third robot marks the place where the number begins, and then the team can calculate like any computer. In a torsion group every straight line closes up, so no distance grows for ever, and the future of the team is a loop that one only has to wait for.

**When two runners meet.** The set of all `n ∈ Z` with `u^n = w v^n` is empty, or one number, or an arithmetic progression that is infinite in both directions (section 4 of the proof). So the chase problem is much tamer than its neighbour, the knapsack problem, which asks for `n, m ≥ 0` with `u^n = w v^m` and more generally for solutions of `u_1^{n_1} ... u_k^{n_k} = g`: the knapsack problem is unsolvable for some nilpotent groups (König, Lohrey and Zetzsche, arXiv:1507.05145), where the chase problem is solvable by Theorem 2.

**What is known and what is added.** The main steps are in print.

- That three finite automata with a line can run any program is a classical idea; for all groups with an element of infinite order it is Theorem 1 of V. Salo and I. Törmä, *Independent finite automata on Cayley graphs*, Nat. Comput. 16 (2017), where the automata define sets of coloured patterns, and it is on our robots page for visits. Their Theorem 6 says that the torsion groups are exactly the groups on which such automata are weaker than Turing machines; this is the closest earlier result to Theorem 1 that we know. That a team in a torsion group stays in a finite region is their Lemma 4 (for a given group with a bound that depends only on the numbers of robots and states), and before that Lemma 3 of their paper *Group-walking automata* (2015). For visits it was found again by Gusev, Ivanov-Pogodaev and Kanel-Belov (arXiv:1812.00716).
- M. Garzon, *Automata on Cayley graphs* (thesis, Illinois 1984), studies, according to its abstract, which questions about automata with pebbles can be decided if the Cayley graph is the input. We have not seen the thesis.
- The solvable cases in Theorem 2 are quick consequences of theorems of Kannan and Lipton (matrices), Lohrey (hyperbolic groups), and Lehnert and Schweitzer (`V`). The case of `2V` is a consequence of the theorem of Belk and Bleak that its torsion problem is unsolvable. The solvable group is built by a method of P. Hall: many central elements, marked by orbits of pairs.
- Added here: the question itself, the count "2, 3 or no number", the chase problem as the exact measure for two robots, and the comparison with finite models. We found no earlier statement of these (search of 2026-12-16: WebSearch on automata and pebbles on Cayley graphs, halting, rendezvous of automata, the orbit problem and knapsack in groups; the papers of Salo and Törmä were read; MathSciNet was not used). It is a small theorem made of known parts, not a hard one.

If the word problem of `G` is not solvable, there is an exact answer too: see [four-robots-see-the-jump-of-the-word-problem](four-robots-see-the-jump-of-the-word-problem.md).

**Open.**

1. Is the chase problem solvable for every one-relator group? For mapping class groups of surfaces? (We have not looked for answers in print.)
2. *With coins.* For a team with coins ask whether it stops with probability 1. For one robot this is a question about a finite Markov chain and easy. Which number of robots makes it unsolvable, and is this still governed by torsion?
