---
rg: 2
id: powers-never-return-at-one-price
kind: claim
title: "In no finitely presented group are infinitely many powers of a nontrivial word tied to conjugates of a fixed word at one price in matrices; it fails for 2 x 2 matrices close to 1, and if it is asked only for visible models, it says that there are none"
distinct_from:
  power-return-certificates-have-linear-area: that bounds the number of relators in a certificate from below; this refutes the inequality of norms itself, whatever its source.
  uniform-power-return-abelianization-barrier: that needs a cursor with a nonzero exponent vector and a certificate by relators; this has neither hypothesis.
  spectral-recurrence-power-return-non-mf-criterion: that shows what the inequality would imply; this shows that the inequality never holds.
---

**ESTABLISHED.** Proof: `powers-never-return-at-one-price-proof`.

**Setting.** `F` is the free group on a finite set `S`, `R` a nonempty finite subset of `F`, `G = F/<<R>>`. For unitary matrices `U = (U_s)`, all of one size, `Def(U)` is the largest `||r(U) - 1||` with `r` in `R`, and `|U - 1|` is the largest `||U_s - 1||`. Let `w` be in `F`, `w ≠ 1` in `F`, and let `M` be an unbounded set of integers. For `m` in `M` let `x_m` be in `F`, such that for one number `L`

    ||x_m(V) - 1|| ≤ L |V - 1|      for all m in M and all V in SU(2)^S.          (1)

Condition (1) holds if every `x_m` is a product of at most `B` conjugates of words of length at most `B`, with one `B`. The main case is `x_m = a_m w a_m^-1` with arbitrary words `a_m`.

**Theorem 1.** There are `m_1, m_2, ...` in `M` and `V_1, V_2, ...` in `SU(2)^S` with

    |V_j - 1| → 0,    Def(V_j) → 0,    ||x_(m_j)(V_j) - w(V_j)^(m_j)|| → 2.

So there is no `C` with `||x_m(U) - w(U)^m|| ≤ C Def(U)` for all `m` in `M` and all unitary `U`, not even for `2 × 2` matrices.

**Theorem 2 (slow growth does not help).** There are `c > 0` and a whole number `ρ ≥ 1` such that every family of prices `C_m` with `||x_m(U) - w(U)^m|| ≤ C_m Def(U)` for all `U` in `SU(2)^S` satisfies `C_m ≥ c |m|^(1/ρ)` for all `m` in `M` with `|m|` large.

**Theorem 3 (visible models only).** Let `d > 0`, `c > 0` and `κ < 2`. Call `U`, of any size, *visible* if `Def(U) < d` and `||w(U) - 1|| > c`. If `||x_m(U) - w(U)^m|| ≤ κ` for all visible `U` and all `m` in `M`, then there are no visible `U`. If `S` has at least two elements, it is enough to assume the inequality for irreducible visible `U`.

**Corollary 1 (clocks).** Let `v ≠ 1` be in `F`, and let `u(x)` be a word in the letters of `S` and one more letter `x`, whose exponents of `x` have a sum `e ≠ 0`. Then for no unbounded set `K` of integers there is a `C` with `||u(v^k)(U) - 1|| ≤ C Def(U)` for all `k` in `K` and all `U` in `SU(2)^S`.

**Corollary 2 (exponents).** If `||q(U) - 1|| ≤ C Def(U)` for all words `q` of a family and all `U` in `U(1)^S`, then the exponents of every `q` satisfy `sum over s of |e_s(q)| ≤ π C l / 2`, where `l` is the largest length of a relator.

## What it closes

- `spectral-recurrence-power-return-non-mf-criterion` is a correct implication whose hypothesis no group satisfies. A word that is not 1 in `G` is not 1 in `F`, so Theorem 1 applies.
- `uniform-power-return-self-hash` is refuted, and so is `proof-carrying-power-return-terminal-authentication`. There the terminal words `c_m` differ from conjugates of `w` by conjugates of finitely many fixed words, so they satisfy (1), and the semantic estimate asked for says that they are close to `w^m` at one price.
- Restricting the inequality to models in which `w` is far from 1 does not revive the plan. By Theorem 3, applied with `d ≤ 1/C`, the restricted inequality with a price `C` is true only if no such model has an error below `d`. That is what was to be proved, and then the conjugating words play no role: the inequality holds for any choice of them.

## The test behind it

*An inequality at one price must also hold close to the trivial model.* If a family of words `q` has one price `C` in matrices, then `||q(V) - 1|| ≤ C l |V - 1|` for all of them: the family is equicontinuous at 1. This is a condition on the words alone. It needs no hypothesis on the group, in particular not that the group is MF, and it can be checked before one looks for a source of the price. Conjugates of finitely many words pass it, and so do commutators `[y, q]` with arbitrary `y` and a fixed `q`. Growing powers of a fixed word do not.

## What it does not close

Words `u(v^k)` in which the exponents of `x` add up to 0, for example `[v^k a v^-k, b]`, pass the test. For them a price counted in relators is excluded by `no-group-has-a-clock-at-bounded-area`, and an inequality of norms with another source is not excluded.

**Status.** Proved by hand by an AI agent, read by two other AI agents, independently of each other, who found it correct. No human expert has read it. Elementary; we do not claim that it is new. No search of the literature was made.
