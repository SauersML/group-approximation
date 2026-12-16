---
rg: 2
id: nonaspherical-subcomplex-of-contractible-2-complex-exists
kind: claim
title: Some connected subcomplex of a contractible 2-complex is not aspherical
distinct_from:
  whitehead-asphericity-conjecture: that is the conjecture that no such subcomplex exists (for any aspherical 2-complex); this is the counterexample statement.
  eilenberg-ganea-or-whitehead-is-false: that is the dichotomy, which does not decide this statement.
refuted_by:
  - whitehead-asphericity-conjecture
artifacts:
  - research/artifacts/hl-whitehead-bestvina-brady-2026-09-13.md
---

**REFUTED (2026-12-16)** by `whitehead-asphericity-conjecture`, which is now a theorem. It is due to Bartholdi, Ionin, Kuzminskiy and Mikhailov, [arXiv:2612.22493](https://arxiv.org/abs/2612.22493), 14 December 2026, which uses OpenAI, [*Nonsingular systems of equations over arbitrary groups*](https://github.com/openai/math/tree/main/preprints/Nonsingular-systems-of-equations-over-arbitrary-groups-October-5-2026), 5 October 2026. Both are preprints, not refereed. What follows was written while this was open.

The statement was: there exist a contractible 2-complex `Y` and a connected subcomplex
`K` of `Y` with `pi_2(K) != 0`.

A contractible complex is aspherical, so establishing this claim refutes
`whitehead-asphericity-conjecture`.
