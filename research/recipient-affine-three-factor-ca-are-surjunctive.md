---
rg: 2
id: recipient-affine-three-factor-ca-are-surjunctive
kind: claim
title: Injective three-factor CA with constant invertible coefficients on each own track are surjective
refuted_by:
  - some-group-is-not-surjunctive
artifacts:
  - research/artifacts/gottschalk-recipient-affine-normal-form-and-fiber-obstruction-2026-09-08.md
---
**REFUTED (2026)** by `some-group-is-not-surjunctive`: this statement implies
`three-factor-finite-alphabet-ca-are-surjunctive` (route `affine-normal-form-reduces-three-factor-surjunctivity`),
which is false. The text below was written while this was open.

For every group G, integer q>=2, and finite positive track count N,
put R=Z/qZ. Let H:(R^N)^G -> (R^N)^G have coordinate rules

    H_i(x)(g)=epsilon_i x_i(g)+B_i((x_j)_(j!=i))(g),

where epsilon_i is a constant unit of R and B_i uses no value of
track i. Suppose every B_i is a finite sum of products of at most
three unary lookup factors. If H is injective, then H is surjective.

Stable changes put every finite-alphabet
CA into this class, as proved in the linked artifacts. Even the
special coefficients +1 and -1 suffice for that reduction.
Bijectivity in each own track with the others fixed is not a
proved substitute for a known bijective invariant fiber.

## Attempts

2026-09-08: The [normal-form artifact](artifacts/gottschalk-recipient-affine-normal-form-and-fiber-obstruction-2026-09-08.md)
constructs `H(x,u)=(x+u,F(x)-x-u)` by reversible local changes, preserving
injectivity, surjectivity, and the three-factor bound. Its own-track
coefficients are `+1,-1`, but the zero-`x` axis is not invariant. After
isolating a preserved certificate, the zero-certificate fiber is a copy
of the original unknown map; the affine elimination formula gives
`u -> F(-u)`. The artifact also rules out the specified constant linear
two-track normalization over finite fields for non-affine `F`. This
normalization obstruction does not cover arbitrary nonlinear changes or
additional tracks. A proof that injectivity forces surjectivity in this universal
recipient-affine class remains missing.
