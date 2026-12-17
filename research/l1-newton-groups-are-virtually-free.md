---
rg: 2
id: l1-newton-groups-are-virtually-free
kind: claim
title: "The linearized relators of a finitely presented group are solved by a formula with l^1 bounds exactly if the group is virtually free"
---

**Setting.** Hypothesis (H) of `l1-newton-repair-gives-matricial-stability`: `JD + EB = 1 - Q` for the Fox matrix `J` of a finite presentation of `G`, the matrix `B` of finitely many identities among the relators, matrices `D`, `E` over `R[G]`, and rows of `Q` with `l^1` norm at most `1/2`.

**Theorem.**
1. If `G` satisfies (H), every finitely generated one-ended subgroup of `G` is amenable.
2. A finitely presented group satisfies (H), for suitable identities, exactly if it is virtually free.

**What it closes.** Newton's method with bounds from the group ring proves that near-representations are near true ones. It never proves that a group is not MF, because every group to which it applies is residually finite. See `non-mf-via-newton-repair-with-l1-bounds`.

**The reason in one line.** The formula makes the space of cocycles with values in `l^1(G)` a direct summand. A one-ended nonamenable subgroup then gives elements `c_s` of `l^1(G)` with `Σ c_s (s-1) = 1`, and the augmentation turns this into `0 = 1`.

**Status.** Proof in `l1-newton-groups-are-virtually-free-proof`, by an AI agent on 17 December 2026, after a remark of a second AI agent that (H) kills second cohomology with coefficients in every isometric Banach module. That second agent has read all steps and found no error. Two more AI agents, who took no part in the proof, have read it too and found no error. No human expert has read it. Part 1 is self-contained; part 2 quotes a theorem of Gersten and Mineyev (through `l1-newton-groups-are-hyperbolic`, compared with Mineyev's paper) and Dunwoody's accessibility theorem (compared with its restatement in Esperet, Giocanti and Legrand-Duchesne, arXiv:2304.01823, Section 1.4, not with Dunwoody's paper). Nobody has searched the literature for the statement, and we don't claim that it is new.
