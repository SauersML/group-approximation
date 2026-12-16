---
rg: 2
id: linton-derived-series-conjecture-fails
kind: claim
title: "Linton's conjecture on the derived series of one-relator groups is false (Le, Lean proof recorded)"
distinct_from:
  linton-rational-derived-series-theorem: that is Linton's theorem for the rational derived series, with a power r^k; this is about the ordinary derived series and the conjecture without the power, which fails.
---
**Source.** Contributed by Linh V. H. Le: *Counterexamples to a Conjecture on the Derived Series of One-Relator Groups*, <https://hexagonmath.org/abs/2612.01034v1>, 10 December 2026. Lean: [`Challenge.lean`](https://github.com/linh-math-proofs/linton-nybergbrodda-2501-18306-c273/blob/6f8c152e60fae569780afee9a278aecaa4da254b/Challenge.lean), theorem `main_target`.

**Status.** Reported, with a Lean proof. Not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts".

**What we checked** (16 December 2026). We read Theorems 1 and 2 of the paper, the Lean statement with its definitions, and in `Solution.lean` that the answer given is "false". We did not run Lean and did not check the proof.

## Statement

For a one-relator group `G = F/<<w>>` let `G^(ω)` be the intersection of the finite terms of its derived series, and `G^(ω+1) = [G^(ω), G^(ω)]`. The conjecture (Linton, arXiv:2407.09272, Conjecture 4.8; Conjecture 2.7.3 in Linton and Nyberg-Brodda, arXiv:2501.18306) says: for every `w` in a free group `F` there is `r` in `F` with `w ∈ r[<<r>>,<<r>>]` and `G^(ω+1) = G^(ω) = <<r>>_G`.

**This conjecture is false.** That is what Lean proves.

**In the paper.** Two counterexamples with two generators, both torsion-free:

1. `w = a t a^4 t^-1 a t a^-4 t^-1`. Here `G^(ω+1) = G^(ω) = <<a^2>>_G ≠ 1` and `G/G^(ω) = C_2 * Z`, but no `r` satisfies both conditions.
2. The Baumslag-Gersten group `BG(1,3) = <a, t | [t a t^-1, a] = a^2>`, which is not residually solvable.

## What it gives us

- Linton's theorem for the **rational** derived series is not touched. All our pages on one-relator groups and soficity use only that theorem, see `linton-rational-derived-series-theorem`.
- An argument that splits a one-relator group along its ordinary derived series cannot assume one relator `r` for the residually solvable quotient. The first example shows why: that quotient has torsion although `G` has none.
