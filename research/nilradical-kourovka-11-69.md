---
rg: 2
id: nilradical-kourovka-11-69
kind: claim
title: Groups that are transitive on pairs (point, 2-set) but not on ordered triples correspond to a pair stabilizer D and a rotation r with one test on products of two (Kourovka 11.69, a classification by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-11-69/),
[Lean theorem `K1169.classification`](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem1169/K1169.lean#L7),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/docs/walkthroughs/11.69.md).
Their record credits P. M. Neumann for the question, W. A. Manning and E. Witt for transitive extensions, J. D. Dixon and B. Mortimer for a double coset criterion, C. H. Li and H. Zhang for finite graphs, and N. V. Ivanov for related presentations.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions, and we followed the proof sketch by hand. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `Ω` be a set with three marked points `a, b, c`, and `e = {a, b}`. A *datum* consists of

- a permutation group `D` on `Ω` that maps `e` to itself, is transitive on the other points, and has no element that fixes `c` and exchanges `a` and `b`;
- a permutation `r` of `Ω` with `a ↦ b ↦ c ↦ a`.

Put `L = D ∪ DrD ∪ Dr^{-1}D`. The datum *passes* if for all `u, v ∈ L`: whenever `uv(e)` meets `e`, then `uv ∈ L`.

1. If the datum passes, `G = LL` is a group. It is transitive on the pairs (point `α`, 2-set not containing `α`) but not on ordered triples of different points, and `D` is the stabilizer of the set `e`.
2. Every group with this kind of transitivity comes from a datum that passes.
3. Two data give isomorphic permutation groups if and only if some bijection of the two sets carries the marked pair to the marked pair, `c` to the third marked point, and one `L` to the other by conjugation.

## The question

Kourovka Notebook 11.69, P. M. Neumann, 1990: *classify* the infinite permutation groups that are transitive in this way but not 3-transitive. The answer is a construction that gives all of them, and a rule for when two agree. Whether it counts as the classification that was asked for is a matter of taste: no list of groups results, and for a given datum one has to check the test for all products of two elements of `L`, usually infinitely many.

## The idea

In such a group no element fixes `c` and exchanges `a, b`, since otherwise the group would be 3-transitive. So some element must rotate `a, b, c`. The set `L` is exactly the set of the group elements that move `e` to a pair that meets `e`. Any pair can be reached from `e` in two such steps, and this gives `G = LL`. Conversely the test for two factors is enough for all words, by induction on the length.

## What it means for us

- **More than asked:** finite groups are included.
- **Our pages:** none is touched.
- **Worth learning:** a group is determined by the "ball of radius one" around a pair, and a closing condition for products of length two is enough, because any two pairs are joined by a third pair that meets both.
- **Next question:** new infinite examples from this recipe. We have not searched for this.
