---
rg: 2
id: raag-membership-is-decidable-iff-coherent
kind: claim
title: "The membership problem in a right-angled Artin group is decidable if and only if the group is coherent (Kazachkov)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Ilya Kazachkov, [*The membership problem for right-angled Artin groups and mapping class groups*](https://arxiv.org/abs/2611.37215), arXiv 2611.37215v1, 27 November 2026, Theorems 1.1, 1.2 and 1.3.

**Statement.** 1. Let `G` be the right-angled Artin group of a finite graph. There is an algorithm for membership in finitely generated subgroups of `G` if and only if the graph has no induced cycle of length at least 4, and this is so if and only if `G` is coherent.
2. If the group of a cycle of length at least 5 embeds in `G`, then `G` contains one fixed finitely generated free subgroup for which membership is undecidable.
3. Let `S` be a connected orientable surface of genus `g` with `p` punctures. If `3g - 3 + p ≥ 2`, then the mapping class group of `S` contains one fixed finitely generated free subgroup with undecidable membership. If `3g - 3 + p ≤ 1`, membership is decidable. The paper has a similar list for nonorientable surfaces.

**The question it answers.** Lohrey and Steinberg, and later Gray and Nyberg-Brodda, asked about the group of the pentagon, as the paper says. The decidable direction of part 1 is due to Kapovich, Weidmann and Myasnikov.

**What it gives us.** Undecidable membership does not need two commuting free groups, and it occurs for a subgroup that is itself free. The same follows for every group that contains the group of the pentagon.
