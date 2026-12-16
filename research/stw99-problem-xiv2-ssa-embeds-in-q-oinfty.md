---
rg: 2
id: stw99-problem-xiv2-ssa-embeds-in-q-oinfty
kind: claim
title: Every strongly self-absorbing C*-algebra other than O_2 embeds into the ultrapower of Q tensor O-infinity (STW Problem XIV, part 2)
root: true
distinct_from:
  stw99-problem-xiv-finite-ssa-quasidiagonal: that is the finite case, quasidiagonality of finite strongly self-absorbing algebras; this is Kirchberg's general conjecture (Abel Conjecture 4.7) that every strongly self-absorbing D other than O_2 embeds into (Q ⊗ O_∞)_ω, equivalently Q ⊗ O_∞ is D-stable, and it implies the finite case by Schafhauser's recent theorem.
artifacts:
  - research/artifacts/stw99-x2-unitary-subgroup-reduction-2026-08-30.md
  - research/artifacts/ssa-self-kunneth-xiv2-audit-2026-08-31.md
---

**Status here, 2026-12-16: open.** With the UCT the answer is yes, as said below. For finite `D` the answer yes would follow from part 1: if `D` is quasidiagonal, then `Q ≅ Q ⊗ D` for the universal UHF algebra `Q`; tensor with `O_∞`. We count part 1 as open without the UCT (`stw99-problem-xiv-finite-ssa-quasidiagonal`).

**Problem XIV(2) of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(Kirchberg, Abel Proceedings Conjecture 4.7; Winter 3.10).  If `D` is
strongly self-absorbing and `D ≇ O_2`, does `D` embed into
`(Q ⊗ O_∞)_ω`?  Equivalently, is `Q ⊗ O_∞ ≅ Q ⊗ O_∞ ⊗ D`?

Schafhauser (arXiv 2024, Corollary 4.6) proved that a positive answer here
implies a positive answer to part 1 (`stw99-xiv2-implies-xiv1`).  With the
UCT the answer is known: the strongly self-absorbing algebras are then
exactly `Z`, the infinite-type UHF algebras, `O_∞`, their tensor products,
and `O_2`, and all but `O_2` embed.  So, like part 1, this problem is the
UCT-free residue of the classification of strongly self-absorbing
algebras, and Problems XV and XVI of STW split off the K-theoretic and
uniqueness components.

## Attempts

* *Earlier wording of this page (16 December 2026), replaced on the same day:* "For finite `D` the answer is yes. By `stw99-problem-xiv-finite-ssa-quasidiagonal` such a `D` is quasidiagonal, so `Q ≅ Q ⊗ D` for the universal UHF algebra `Q`; tensor with `O_∞`. Open: purely infinite `D` other than `O_2` that are not known to satisfy the UCT."
* The `O_2`-exception is forced by the unit class.  A unital embedding
  `O_2 -> (Q tensor O_infinity)_omega` would send
  `[1_(O_2)] = 0` to the non-torsion unit class of the target ultrapower,
  contradicting `embeddable-unit-class-non-torsion`.  In particular one
  must NOT use the false assertion that `O_2` embeds unitally into every
  Kirchberg algebra: `O_infinity` itself is blocked by
  `[1_(O_infinity)] != 0`.  The absorption identity
  `(Q tensor O_infinity) tensor O_2 = O_2` gives the same exception.
* Any counterexample is a strongly self-absorbing algebra outside the
  known list, hence (through classification) a UCT counterexample; no
  candidate construction is known.  Winter's "microcosm" heuristic makes
  this and Problem XIII the concentrated form of the UCT problem
  (Problem II of STW).
* `ssa-qoinfty-absorption-forces-rational-k-profile` gives a UCT-free
  necessary condition: every positive instance satisfies
  `K_0(D) tensor Q ~= Q` (unit to one) and
  `K_1(D) tensor Q=0`. Thus any exotic SSA algebra other than `O_2`
  with a different rational profile refutes XIV(2) immediately. The
  converse is not asserted: rational K-theory contains no embedding or
  central-sequence data.
