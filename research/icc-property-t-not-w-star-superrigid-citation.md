---
rg: 2
id: icc-property-t-not-w-star-superrigid-citation
kind: route
title: Import Zhou's ICC Kazhdan pair with isomorphic group factors
target: icc-property-t-not-w-star-superrigid
requires: []
---

Citation import, not a reproof.  Theorem A and the construction were read from
the LaTeX source of Shuoxing Zhou, *ICC Property (T) Groups without
W\*-Superrigidity*, supplied 2026-08-19; the paper is
[arXiv:2608.02327](https://arxiv.org/abs/2608.02327), v1 submitted 3 August 2026, v2 on
4 September 2026.  The ingestion note
`research/artifacts/connes-rigidity-counterexample-2026-08-19.md` records which
steps were re-derived here (the linearity and cocycle identity of `ell`, the
shear identity `J_q(z) = calR(qz) - calR(z)`, Haar preservation, and the
nonsplitness of `E_ell`) and which were read but not audited (the relative
property (T) estimate and ICC).

The parallel OpenAI Astra family is countably many pairwise nonisomorphic ICC
Kazhdan groups `Lambda, Gamma_0, Gamma_1, ...` with a common group factor. The
`Gamma_n` are mutually commensurable. `Lambda` has no element of order 4 and the
`Gamma_n` have one; the `Gamma_n` are told apart from each other by counting: let `E_n` be the torsion
subgroup of `Gamma_n` and `E_n[2]` its elements with `2a = 0`; the elements of the
quotient `E_n[2]/2E_n` with a finite orbit under `Gamma_n/E_n` form a group of order
`2^(4n)` (chapter 4 of <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>, Theorem 1.2 and
Section 6.5).
This is a second, independent
witness for the same claim, announced 2026-08-01.  This route does not depend
on which of the two came first: the claim is an existence statement and either
source establishes it.

This route asserts only that the cited theorem says what this graph records it
as saying.  It asserts nothing about `Gamma_1` and `Gamma_2` beyond the four
listed properties — in particular nothing about their soficity or
hyperlinearity, which the ingestion note explains is left open on purpose.
