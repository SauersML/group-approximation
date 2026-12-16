---
rg: 2
id: nilradical-kourovka-19-39
kind: claim
title: A hereditary soluble formation whose minimal non-members have prime order or are minimal nonsupersoluble need not be saturated (Kourovka 19.39, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-19-39/),
[Lean theorem `K1939.kourovka_19_39`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem1939/K1939/Theorem.lean#L41),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/19.39.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a class `F` of finite soluble groups, closed under subgroups, quotients and finite direct products (so a hereditary formation), such that

1. every finite group outside `F` whose proper subgroups all lie in `F` has prime order or is a minimal nonsupersoluble group;
2. `F` is not saturated: some finite `X` is not in `F` although `X/Φ(X)` is, where `Φ(X)` is the Frattini subgroup.

In the construction, not in the final statement: `F` consists of the {2,5}-groups in which no subgroup acts as the quaternion group on an elementary abelian 5-section. In the written sketch only: `X` has order 50,000.

## The question

Kourovka Notebook 19.39, S. F. Kamornikov, 2018: must a hereditary soluble formation be saturated if all its critical groups have prime order or are critical for the supersoluble groups? **Answer: no.** The question is answered as printed.

## The idea

Forbid one action: the quaternion group acting faithfully on an elementary abelian 5-section. A group that is minimal with this action is a 5-group extended by a 2-group, and in its proper subgroups only commuting operators of order dividing 4 are left. These are diagonal over `F_5`, which makes the proper subgroups supersoluble. For the failure of saturation take two actions on 5-groups that are both harmless, one dihedral and one by scalars. Their product is quaternion, and it appears on the commutator subgroup, which lies inside the Frattini subgroup. So the quotient does not show it.

## What it means for us

- **More than asked.** An explicit formation and an explicit group.
- **Our pages.** None; this is not one of our subjects, and the result is entered for completeness.
- **Next question.** Does the answer change if groups of prime order are not allowed as critical groups, that is, if `F` contains all groups of prime order?
