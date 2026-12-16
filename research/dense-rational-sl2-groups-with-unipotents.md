---
rg: 2
id: dense-rational-sl2-groups-with-unipotents
kind: claim
title: "A subgroup of SL_2(Q) that is dense in SL_2(R) and contains a nontrivial unipotent is, in a rational basis, a congruence subgroup over the integers with some primes inverted (Wang, Lean proof recorded)"
distinct_from:
  arithmeticity-in-sl6z-is-undecidable: that is a reported undecidability result for dense subgroups of SL_6(Z) in the Zariski sense; this is a classification in SL_2(Q) for real density with a unipotent element.
---
**Source.** Contributed by Ziheng Wang: *Arithmeticity of rational two-parabolic groups*, <https://hexagonmath.org/abs/2612.02352v1>, 15 December 2026. Lean: [`Challenge.lean`](https://github.com/wingsyuyi-satori/math-research/blob/6ab2d0a6123460eebd6c58ccac05762cde25f005/rational-arithmeticity/lean/Challenge.lean), theorems `pair_stabilizer` and `dense_congruence`.

**Status.** Reported, with a Lean proof. Not refereed, not registered. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts"; the source says that Wang directed the research and that OpenAI Codex contributed substantially to mathematics, text and Lean. The proof uses a theorem of OpenAI on shifted primes; by the README the Lean project contains a proof of it, ported from Yao Xu's.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.2, the four Lean statements with their definitions, and the README. We did not run Lean and did not check the proof.

## Statement

For a set `S` of primes let `Z[1/S]` be the ring of rational numbers whose denominators have only prime factors in `S`. A subgroup of `SL_2(Z[1/S])` is a congruence subgroup if it contains all matrices that are 1 modulo `m`, for some `m ≥ 1`.

**Theorem 1.2.** For a subgroup `G` of `SL_2(Q)` the following are equivalent:

1. `G` is dense in `SL_2(R)` and contains a unipotent element different from 1;
2. for some matrix `P` in `GL_2(Q)` and some nonempty set `S` of primes, possibly infinite, `P^-1 G P` is a congruence subgroup of `SL_2(Z[1/S])`.

Then `S` is the set of primes at which `G` is unbounded, and `G` is finitely generated exactly when `S` is finite.

**Theorem 1.1.** Let `q = s/t` in lowest terms with `0 < |q| < 4`. The matrices with rows `(1, 1), (0, 1)` and `(1, 0), (q, 1)` generate the group of all matrices in `SL_2(Z[1/t])` that fix the first basis vector modulo `s`. Its index is `s^2` times the product of `1 - 1/p^2` over the primes `p` dividing `s`.

Theorem 1.1 is Conjecture 1.2 of Hao, arXiv:2607.04580. No finite generation is assumed in Theorem 1.2.

## What it gives us

- Dense subgroups of `SL_2(Q)` with a unipotent have no thin examples: density in the real group already forces finite index in a conjugate of `SL_2(Z[1/S])`. So their finite quotients and their membership problem are those of congruence subgroups.
- With `identity-problem-undecidable-in-sl2-over-z-1-p`: for semigroups in the same groups the membership problem is reported to be undecidable.
- Groups without unipotent elements are not covered. The source says that it neither assumes nor proves the general hypothesis of Greenberg and Shalom on dense commensurators.
