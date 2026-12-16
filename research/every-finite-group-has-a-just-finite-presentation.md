---
rg: 2
id: every-finite-group-has-a-just-finite-presentation
kind: claim
title: "Every finitely presented group has a finite presentation in which leaving out any one relation gives a group with a nonabelian free subgroup and without property (FA); so every finite group has a just finite presentation: Kourovka 21.10 (Lackenby)"
---
**Source.** Marc Lackenby, *Every finite group admits a just finite presentation*, [arXiv:2605.10402v2](https://arxiv.org/abs/2605.10402v2), version 2 of 4 November 2026, Theorems 1, 2, 4 and 8 and Corollaries 3 and 5.

**Status.** By the arXiv page accepted by the Journal of Group Theory. By the source the first version was produced with the AI co-mathematician of Google DeepMind; the author closed a gap in its argument, and Theorem 4 and Corollary 5 were suggested by the referee. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 21.10 as solved by it. The route below writes the proof out in our words.

## Statement

A group has *property (FA)* if every action on a tree has a fixed point.

**Theorem.** Every finitely presented group has a finite presentation `⟨X | R⟩` such that for every relation `r` in `R` the group `⟨X | R without r⟩` contains a nonabelian free subgroup and does not have property (FA).

**Corollary.** Let `P` be one of these properties: finite; property (FA); property (T); amenable; soluble; virtually polycyclic. Every finitely presented group with property `P` has a finite presentation in which leaving out any one relation gives a group without property `P`. For each of these properties implies property (FA) or excludes nonabelian free subgroups; for property (T) this is a theorem of Y. Watatani.

So a finitely presented group with property (T) has a presentation in which every single relation is needed for property (T).

## What it answers

Problem 21.10 (Y. Barnea): does every finite group have a finite presentation that no longer presents a finite group when any one relation is left out? Yes. The source asks whether this is possible with the smallest number of generators, for noncyclic groups.
