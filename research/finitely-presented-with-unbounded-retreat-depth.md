---
rg: 2
id: finitely-presented-with-unbounded-retreat-depth
kind: claim
title: "There are finitely presented groups in which one must go back arbitrarily far to leave some dead ends; whether this happens can depend on the generators"
distinct_from:
  deep-dead-ends-for-every-generating-set: "that has unbounded retreat depth for every generating set, in groups that are not finitely presented; here the groups are finitely presented and given by matrices, for one generating set"
  one-group-with-retreat-depth-near-half-the-length: "that is about the ratio of retreat depth and length, in a group with infinitely many relators; here the ratio is 1/(d+2) and the group is finitely presented"
  tidy-walks-through-one-ended-groups: "that shows that for finitely presented groups with one end a spiral exists exactly if the retreat depth is bounded; here are such groups without a spiral"
---

**In plain words.** In a maze you may stand at a place from which every way out first leads back towards the entrance. The *retreat depth* of the place says how far back you must go. If the maze is an infinite group with finitely many rules, can this distance grow without bound? Yes. The examples are well-known groups of 2 × 2 matrices, close relatives of the lamplighter group. And it can depend on the streets one draws: in the product of two such groups the right choice of streets removes all dead ends of this kind.

**Words.** `S` is a finite generating set of an infinite group `G`, `|g|` is the word length and `B(r)` the closed ball `|h| ≤ r`. The *retreat depth* `rd(g)` is the least `t ≥ 0` such that `g` lies in an infinite component of the Cayley graph without `B(|g| - t - 1)`. (Gournay's number is larger by 1.) A group is of *type `F_k`* if it has a `K(G,1)` with finitely many cells of dimension at most `k`; `F_2` means finitely presented. The *Diestel–Leader graph* `DL_d(q)` has as vertices the lists `(x_1, ..., x_d)` of vertices of `d` trees. In each tree every vertex has one parent and `q ≥ 2` children. In one step one coordinate goes up to its parent and another one goes down to a child. The vertices are those that can be reached from a fixed vertex `o = (o_1, ..., o_d)`; so the total height never changes.

## Statement

1. Let `d ≥ 2`, `q ≥ 2`, `N ≥ 1`. Let `g` be a vertex of `DL_d(q)` such that in each of the `d` trees the shortest way from `o_i` to `g_i` goes `N` steps up and then `N` steps down. Then `|g| = (d+2)N` and `rd(g) = N`.
2. So for each `k ≥ 2` there is a group of type `F_k` with a finite generating set for which the retreat depth is unbounded. For `k = 2`, a finitely presented one is

   `Γ_3(q) = ⟨a, s, t | a^q = 1, [a, a^t] = 1, [s, t] = 1, a^s = a a^t⟩`.

3. For each `k ≥ 2` there is a group of type `F_k` which has unbounded retreat depth for one finite generating set, while for another one the retreat depth of every element is 0. One can take `Γ × Γ` with `Γ` as in item 2.
4. `Γ_3(q)` has one end and, for the generating set with Cayley graph `DL_3(q)`, no *spiral*: no walk with bounded steps through all elements, each once, that never comes back by more than a constant.

DERIVATION
finitely-presented-with-unbounded-retreat-depth-proof

## The questions that this answers

A. Gournay, *A remark on the connectedness of spheres in Cayley graphs*, arXiv:1401.5249, last section:

* (ii) "Is uniformly bounded retreat depth invariant of the generating set amongst groups with a finite presentation?" **No**, by item 3. Brieussel and Gournay (arXiv:1606.02506, section 7) had noticed that one finitely presented group with unbounded retreat depth would be enough for this, by the product trick that we use in item 3.
* (iv) "If `Γ` is such that `K(Γ,1)` is finite, is the retreat depth uniformly bounded?" We do not know.
* (v) "Can one relax "finite `K(Γ,1)`" to `F_k` or `FP_k` (for some `k`) in (iv)?" **No**, for no `k`, by item 2. (Type `F_k` implies `FP_k` over every ring.)

J. Brieussel and A. Gournay, *Connectedness of spheres in Cayley graphs*, arXiv:1606.02506, Question 9.5, ask for a group `G` with a quotient `Q` that has bounded retreat depth and connected spheres for the induced generating set, while `G` has unbounded retreat depth, or does not have connected spheres, or both. The first of the three already happens for their own example, the product of two lamplighter groups over `Z^2` (their Corollary 7.5). What `Γ_d(q) -> Z^(d-1)`, `d ≥ 3`, adds is that `G` can be finitely presented (end of the proof). The kernel is not finitely generated there, so the version with a finitely presented kernel stays open. The other two alternatives do not happen there, since finitely presented groups with one end have connected spheres.

Item 4 answers open problem 1 of [tidy walks](tidy-walks-through-one-ended-groups.md).

## How much of this is new

Little had to be added. M. Stein and J. Taback, *Metric properties of Diestel–Leader groups*, arXiv:1202.4199, computed the word length in these groups. They showed that the same elements `g` have length `(d+2)N` (Lemma 14) and are dead ends of depth at least `N` (Theorem 12). S. Cleary and T. Riley (arXiv:math/0406443) had shown before that `Γ_3(2)` has dead ends of unbounded depth, for a similar but different generating set (there the elements have length `6n`). But there *depth* is the distance to the nearest longer element, and in that sense a deep dead end may still have a way out that goes back by a few steps only, or not at all. The step from depth to retreat depth is what we add: whoever leaves must pass a vertex where one of the `d` coordinates has come up to its highest point, and all these vertices have length at most `(d+1)N`. With the formula of Stein and Taback this takes a few lines. The proof here does not use their formula.

That the graphs are Cayley graphs of groups of type `F_(d-1)` is due to L. Bartholdi, M. Neuhauser and W. Woess, *Horocyclic products of trees*, arXiv:math/0601417.

**Searched on 16 December 2026:** the index of this repository and six web searches (excerpts only) on retreat depth and strong depth for finitely presented groups, for Diestel–Leader groups and for Houghton groups. Semantic Scholar lists 15 papers that cite Stein and Taback and 5 that cite Gournay's note; of these we read the paper by Brieussel and Gournay, and of the others only the titles. We also read Silva (arXiv:2206.08775), Lehnert (arXiv:math/0703636) and the definition of retreat depth in Warshall (arXiv:math/0703926). We found no earlier answer.

## The idea

In one tree, `g_i` hangs on a branch that leaves the way up at a point `a_i`, `N` steps above the start. As long as nobody climbs back to `a_i`, the branch stays the same. There are only finitely many positions with these `d` branches, so whoever wants to get away must climb to some `a_i`. But the total height is constant: if one coordinate is up at `a_i`, the others are further down, and the place is nearer to the start than `g` is. The reason is the last part of the trip. To reach `g` one must visit all `a_i` and then come down from the last one, which forces the others up again. If one of the ends *is* its `a_i`, one saves these `N` steps.

## What it is not

* The retreat depth is unbounded for one generating set. For all generating sets of one finitely presented group we do not know it. (The groups in [deep dead ends for every generating set](deep-dead-ends-for-every-generating-set.md) are not finitely presented.)
* The groups contain elements of finite order, and `Γ_d(q)` is not of type `F_d`. So nothing follows for groups with a finite `K(Γ,1)`.
* J. Lehnert had suggested the Houghton groups `H_k`, `k ≥ 3`, for questions (ii) and (v). We say nothing about them.

## Open problems

1. Is the retreat depth bounded in each group with a finite `K(Γ,1)`? (Gournay's question (iv).)
2. Is there a finitely presented group with unbounded retreat depth for every finite generating set?
3. How large can `rd(g)/|g|` be for long elements of a finitely presented group? For our elements it is 1/5 if `d = 3`. The upper bound is 1/2.
