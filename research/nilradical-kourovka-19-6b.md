---
rg: 2
id: nilradical-kourovka-19-6b
kind: claim
title: In a residually finite proper amalgam over a subgroup that satisfies a law, every non-near generator lies in the amalgamated subgroup (Kourovka 19.6(b), answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-19-6b/),
[Lean theorem `K196.kourovka_19_6b`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem196b/K196/Theorem.lean#L74),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/19.6b.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

Let `G = A *_H B` be a free product with amalgamation in which `H` is a proper subgroup of both `A` and `B`. Suppose that `G` is residually finite and that some nontrivial word vanishes under all substitutions from `H`. Then `λ(G) ≤ H`.

Here `λ(G)`, the lower near Frattini subgroup, is the set of all `x ∈ G` such that for every subset `S` of `G`: if `⟨S, x⟩` has finite index, then `⟨S⟩` has finite index. There is no condition on the cardinality of `A`, `B` or `H`, and none of them has to be finitely generated.

## The question

Kourovka Notebook 19.6(b), M. K. Azarian, 2018, printed as a conjecture: if `G` is residually finite and `H` satisfies a nontrivial identical relation, then `λ(G) ≤ H`. **Answer: yes**, for proper amalgams. The word "proper" is needed: in `1 *_1 C_2` every subgroup has finite index, so `λ(G) = G`. Part (a), about nilpotent factors and the larger upper near Frattini subgroup, is not treated.

## The idea

Let `D` be the set of elements that land in the image of `H` in every finite quotient. Since `G` is residually finite, the law of `H` holds on `D`. If the normal subgroup `λ(G)` were not inside `H`, it would contain a free pair (the infinite dihedral case is separate), so some `x ∈ λ(G)` would have no power in `D`. If both factors leave `D`, a finite quotient reduces everything to an amalgam over a finite group. If one factor lies in `D`, one builds a subgroup from many conjugates and leaves out those that belong to a single coset. This subgroup has infinite index, and `x` alone brings the missing conjugates back, so `x` is not in `λ(G)`.

## What it means for us

- **More than asked.** The subgroup `H` may be infinitely generated and of any cardinality; since `λ(G)` is normal, it even lies in the intersection of all conjugates of `H`.
- **Our pages.** None about near Frattini subgroups. The trick of leaving out the conjugates of one coset is a clean way to make a subgroup of infinite index that one given element repairs.
- **Next question.** Part (a): if `A` and `B` are nilpotent, does the upper near Frattini subgroup (the intersection of all nearly maximal subgroups) lie in `H`?
