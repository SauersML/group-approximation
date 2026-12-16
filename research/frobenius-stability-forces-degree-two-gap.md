---
rg: 2
id: frobenius-stability-forces-degree-two-gap
kind: claim
title: A finitely presented Frobenius stable group has a uniform gap for degree-one coboundaries over all finite-dimensional unitary representations, and all its cup products of degree-one classes with such coefficients vanish
distinct_from:
  schatten-stability-always-has-a-linear-rate: that is about the rate of stability; this uses it to derive necessary conditions on second cohomology.
  rf-frobenius-stable-kazhdan-group-without-t2: that shows that second cohomology with finite-dimensional coefficients can be nonzero for a stable group; this says what must hold all the same.
---
**Setting.** Let `Gamma = <S | R>` be finitely presented. We take `S` to contain a formal inverse letter for each
of its letters, and `R` to consist of positive words in `S`, including the words `s s^(-1)`. Every finitely
presented group has such a presentation, and stability does not depend on the presentation. For a unitary
representation `V` let `C^1(V) = V^S` and `C^2(V) = V^R` with the maximum norms, and let
`d = d_V : C^1(V) -> C^2(V)` be the Fox derivative: for `r = s_1 ... s_l`,

    (d b)(r) = sum_i (s_1 ... s_(i-1)) . b(s_i).

Its kernel is the space `Z^1(V)` of 1-cocycles. A free resolution of `Z` over `Z Gamma` can be chosen with
these terms in degrees 1 and 2, so `H^2(Gamma; V)` is the kernel of the next differential in `V^R`,
modulo the image of `d`.

**Statement.** Let `Gamma` be Frobenius stable. Then:

1. *(Uniform gap.)* There is a constant `C` such that for every finite-dimensional unitary
   representation `V` and every `b in C^1(V)`, `dist(b, Z^1(V)) <= C ||d b||`. The constant does not
   depend on `V` or its dimension.
2. *(Cup products vanish.)* Let `U, V, W` be finite-dimensional unitary representations,
   `z_1 in Z^1(Gamma; Hom(V,W))` and `z_2 in Z^1(Gamma; Hom(U,V))`. Then the product
   `z_1 cup z_2` is zero in `H^2(Gamma; Hom(U,W))`.

**Consequences.**

- (i) If `V` is the Hilbert space sum of any family of finite-dimensional unitary
  representations, then `H^2(Gamma; V)` is Hausdorff.
- (ii) On the compact space `Hom(Gamma, U(k))` the function `pi -> dim Z^1(Gamma; pi)` is locally
  constant. In particular, if nontrivial characters `chi_j : Gamma -> U(1)` converge to the
  trivial one, then `dim H^1(Gamma; chi_j) = b_1(Gamma) - 1` for all large `j`, as for a free group.

**What it means for the question which part of `(T_2)` stability needs.** `(T_2)` asks for
vanishing for unitary representations without invariant vectors. A stable group need not have it, even
with one-dimensional coefficients: `GSp_2g(Z)` with `g >= 3` is an example
(`rf-frobenius-stable-kazhdan-group-without-t2`). But it must have the properties 1 and 2 on
all finite-dimensional unitary representations at once. Vanishing for each finite-dimensional
representation, without the uniform bound, is not sufficient: see
`bs12-has-no-fd-h2-but-is-not-frobenius-stable`.

**Examples.** For `Z^2` and a nontrivial character `chi` we have `H^1(Z^2; chi) = 0`, and
`b_1 - 1 = 1`. So (ii) shows again that `Z^2` is not Frobenius stable. For the fundamental group of
a closed orientable surface of genus `g >= 1`, `dim H^1(chi) = 2g - 2` for `chi` nontrivial and
`b_1 - 1 = 2g - 1`. So it is not Frobenius stable. (Both facts are known. F. Glebe, arXiv:2312.01533,
proves for finitely generated groups that a nontorsion cup product of two classes in `H^1(Gamma; Z)`
excludes stability in every unnormalized Schatten norm with `p > 1`. For `p = 2` and finitely
presented groups that theorem follows from the case of trivial coefficients of 2, since the kernel of
`H^2(Gamma; Z) -> H^2(Gamma; C)` is a torsion group.)

**Limits.** The conditions 1 and 2 are necessary. We do not claim that they are sufficient, and we
expect that they are not. We found no earlier statement of 1 or of 2 with nontrivial coefficients in
arXiv and web searches on 2026-12-15.
