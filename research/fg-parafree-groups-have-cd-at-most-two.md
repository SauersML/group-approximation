---
rg: 2
id: fg-parafree-groups-have-cd-at-most-two
kind: claim
title: "Every finitely generated parafree group has vanishing second homology and cohomological dimension at most two (Tursunbaev and Ignatev; Kourovka 17.90)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Artur Tursunbaev and Egor Ignatev, [*The Strong Parafree Conjecture and the Baumslag–Mikhailov Problem*](https://arxiv.org/abs/2612.22867), arXiv 2612.22867v1, 14 December 2026, Theorems 1.1 and 1.2.

**Statement.** A group is *parafree of rank r* if the intersection of its lower central series is trivial and its nilpotent quotients `G/γ_n(G)` are those of the free group of rank `r`.
1. Let `G` be a finitely generated parafree group. Then `H_2(G; Z) = 0` and the cohomological dimension of `G` over `Z` is at most 2. If `G ≠ 1`, then for every prime `p` it has a normal subgroup of `p`-power index that maps onto `Z` with free kernel.
2. Let `b` be a Hall basic commutator in a free group with basis `X`. Then `<X | b>` is residually torsion-free nilpotent, and `<X | b^(p^e)>` is residually a finite `p`-group for every prime `p` and every `e ≥ 0`.

**The question it answers.** Part 1 is the strong form of Baumslag's parafree conjecture and answers Problem 17.90 of the Kourovka Notebook. Part 2 answers a problem of Baumslag and Mikhailov. The authors recall that part 1 fails for countable parafree groups that are not finitely generated (Ivanov, Mikhailov and Zaikovskii).

**What it gives us.** For approximation nothing new: these groups are residually nilpotent by definition, so they are LEF, see `residually-nilpotent-implies-lef`. New is the structure: a subgroup of finite index is an extension of a free group, possibly of infinite rank, by `Z`.
