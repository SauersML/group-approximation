---
rg: 2
id: nilradical-kourovka-4-9
kind: claim
title: For some finitely generated torsion-free nilpotent group G no two of the groups Aut(G), Aut(Aut(G)), ... are isomorphic (Kourovka 4.9, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-4-9/),
[Lean theorem `K49.kourovka_4_9_negative`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem49/K49/End.lean#L55),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/4.9.md).
Their record gives credit for earlier work to S. Haller (the family of nilpotent lattices), R. Lutowski and A. Szczepański (an earlier calculation of this kind for crystallographic groups).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a finitely generated torsion-free nilpotent group `G` such that the groups `A_1 = Aut(G)`, `A_2 = Aut(A_1)`, `A_3 = Aut(A_2)`, ... are pairwise not isomorphic.

**In the written sketch only:** `G` is a lattice of nilpotency class 3 with five coordinates, and the largest nilpotent normal subgroup of `A_j` has an abelianization whose torsion has order `2^(j-1)`.

## The question

Kourovka Notebook 4.9 (arXiv:1401.0300v52), G. Baumslag, 1973: let `G` be a finitely generated torsion-free nilpotent group. Are there only finitely many groups, up to isomorphism, in the sequence `Aut(G), Aut(Aut(G)), ...`? **Answer: no, not always,** as printed.

## The idea

Each `A_j` acts on a plane `Z^2` through all of `GL_2(Z)`, and its largest nilpotent normal subgroup `N` is an extension of `Z^2` by a lattice of matrices. Commutators in `N` are `k` times the determinant times one fixed central element `e` that is not a multiple of another one. In the next automorphism group half of `e` appears as a new central element, because the determinant acts on the line of `e` by both signs. The commutators stay the same, so `k` doubles: 1, 2, 4, 8, ... And `k` can be read off from the abstract group.

## What it means for us

- **More than asked:** no two members of the sequence are isomorphic, and a simple invariant tells them apart.
- **Our pages:** none of our pages is about automorphism towers. The groups `A_j` are infinite, finitely generated and residually finite (automorphism groups of finitely generated residually finite groups are residually finite), so this is not about approximation.
- **Next question:** where does the tower end if one continues it over all ordinals? By Hamkins every tower ends. The number `k` suggests that something is stable at the first limit, because then `e` can be halved for ever. This is a guess.
