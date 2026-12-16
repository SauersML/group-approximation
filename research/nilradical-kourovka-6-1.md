---
rg: 2
id: nilradical-kourovka-6-1
kind: claim
title: The locally finite groups in which every proper subgroup contains the double centralizer of each of its elements are the unions of finite groups that pass a finite test step by step (Kourovka 6.1, by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-6-1/),
[Lean theorem `K61.kourovka_6_1`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem61/K61/Theorem.lean#L14),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/6.1.md).
Their record gives credit for earlier work to W. Gaschütz, S. E. Stonehewer and G. Zacher (the stronger property), W. Hodges and K. Hickin (centralizers in universal locally finite groups), T. Rzepecki, R. Sklinos and S. Song (double centralizers in homogeneous groups).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

For `x` in a group `G` let `CC(x)` be the centralizer of the centralizer of `x`. Call `G` *good* if `CC(x) ≤ L` for every proper subgroup `L` and every `x ∈ L`.

For finite subgroups `H ≤ K` say that `K` *separates* `H` if for each cyclic `C ≤ H` and each abelian `A` with `C ≤ A ≤ H` and `[A:C]` prime some element of prime power order in `K` commutes with exactly those elements of `A` that lie in `C`.

1. A group `G` is locally finite and good if and only if it is the union of a directed family of finite subgroups in which every member `H` is separated by some member `K ≥ H`.
2. Every finite group embeds in a finite group that separates it.
3. Two groups with such families are isomorphic if and only if the members of the first family embed in members of the second, compatibly with inclusions, such that the images reach every member of the second.

## The question

Kourovka Notebook 6.1 (arXiv:1401.0300v52), V. A. Antonov and N. F. Sesekin, 1978: describe the locally finite groups all of whose proper subgroups are weakly C-closed (this is *good* above). Gaschütz studied the finite groups with the stronger property that all proper subgroups are centralizers of centralizers. **Answer: a construction that gives exactly these groups, with a finite test at each step.** It is not a list.

## The idea

Being good means exactly that `CC(x)` is the cyclic group `<x>` for every `x` (if `x` generates `G`, then `G` is abelian and `CC(x) = G`). For this one needs, for every `h` outside `<x>`, an element that commutes with `x` but not with `h`. In a locally finite group finitely many such witnesses for a finite subgroup lie in a larger finite subgroup. For point 2 let `H` act on two copies of itself and add, for each cyclic `C`, the permutation that exchanges the two copies above `C`.

## What it means for us

- **More than asked:** point 2: every finite group can be the first step.
- **Our pages:** none. Hall's universal group is good (Hodges).
- **Next question:** none that we would take up.
