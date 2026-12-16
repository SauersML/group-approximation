---
rg: 2
id: nilradical-kourovka-13-31
kind: claim
title: The greedy algorithm can produce arbitrarily long bases for finite primitive permutation groups that have a base of three points (Kourovka 13.31, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-13-31/),
[Lean theorem `K131.kourovka_13_31`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem1331/K131/Theorem.lean#L6),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/13.31.md).
Their record credits P. J. Cameron for the question, K. D. Blaha for intransitive lower bounds, S. Brenner, C. del Valle and C. M. Roney-Dougal for an earlier primitive example, and R. F. Bailey and P. J. Cameron for the base criterion for product actions.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

A *base* of a permutation group is a sequence of points that only the identity fixes. A base is *greedy* if each point is taken from a largest orbit of the stabilizer of the points before it, until the stabilizer is trivial.

For every `t` there is a finite primitive permutation group that has a base of three points, has none of two points, and has a greedy base with at least `t` points.

## The question

Kourovka Notebook 13.31, P. J. Cameron, 1995: is there a constant `c` such that for every finite primitive group the greedy algorithm gives a base of size at most `c` times the smallest size? **Answer: no.** The question is answered as printed. In fact no function of the smallest base size is a bound.

## The idea

- Put the points of a primitive group `G` in an array and let `G` act in each cell, with all permutations inside the rows and all permutations of the rows. This action is primitive again.
- Start with the constant array. The next greedy choice is the array with the most different images. Choose the number of rows so that in this array one special row occurs exactly once and one special cell in it is unique.
- The stabilizer then contains a free copy of the old point stabilizer acting in that cell, and the greedy algorithm still has to finish the old work there. One step more than before.
- Three points stay enough, because `G` has many different regular triples and each cell can get its own.
- Start with the affine group of a large prime field and repeat.

## What it means for us

- **More than asked:** the smallest base size stays 3, the least value for which this can happen: for a base of two points the greedy algorithm is always right.
- **Our pages:** none is touched.
- **Next question:** whether there is a constant for almost simple primitive groups. The groups here are iterated products. We have not searched for this.
