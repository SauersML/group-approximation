---
rg: 2
id: orbifold-iitaka-subadditivity-holds
kind: claim
title: "For a fibration of compact complex manifolds of Fujiki class C with a rational simple normal crossing boundary, the Kodaira dimension of the pair is at least that of a very general fibre plus that of the orbifold base (OpenAI)"
---
**ESTABLISHED (literature import)** by `orbifold-iitaka-subadditivity-holds-via-openai`. The theorem is due to
OpenAI, [*Orbifold and logarithmic Iitaka subadditivity*](https://github.com/openai/math/tree/main/preprints/Orbifold-and-logarithmic-Iitaka-subadditivity-September-26-2026), 26 September 2026.

The result on equality is in OpenAI, [*The reverse logarithmic Kodaira inequality and additivity*](https://github.com/openai/math/tree/main/preprints/The-reverse-logarithmic-Kodaira-inequality-and-additivity-September-26-2026), 26 September 2026.

**In plain words.** The Kodaira dimension measures how many forms of top degree, and of their powers, a complex manifold has. If a manifold `X` is made of fibres `F` over a base `Y`, one expects `kappa(X) >= kappa(F) + kappa(Y)`. This is Iitaka's conjecture. The first paper proves it, and a more general form in which one may allow poles along a boundary, also of fractional order, and in which multiple fibres
count for the base. The second paper shows that for projective families that are smooth, together with all parts of their boundary, outside the boundary of the base, there is equality in the form with poles along both boundaries. (Without the poles this would be false, for example for many elliptic surfaces over the projective line.)

**Statement.** All fibrations have connected fibres, and a boundary is a sum of divisors with simple normal crossings and rational coefficients in `[0, 1]`. We put `(-oo) + a = -oo`.

1. (Orbifold subadditivity.) Let `X` be a smooth compact connected complex manifold that is bimeromorphic to a compact Kaehler manifold, `D` a boundary on it, and `f: X -> Y` a surjective holomorphic map with connected fibres onto a normal compact irreducible complex space. For a very general fibre `F`, `kappa(X, K_X + D) >= kappa(F, K_F + D|F) + kappa(f | D)`. Here `kappa(f | D)` is Campana's Kodaira dimension of the orbifold base, which takes the multiplicities of the fibres and the coefficients of `D` along them into account and is an infimum over
birational models.
2. In particular, let `f: X -> Y` be such a map between smooth manifolds of this kind, with reduced boundaries `D_X`, `D_Y` with simple normal crossings and the support of `f^* D_Y` contained in `D_X`. Then `kappa(X, K_X + D_X) >= kappa(F, K_F + D_X|F) + kappa(Y, K_Y + D_Y)`. With empty boundaries this is `kappa(X) >= kappa(F) + kappa(Y)`.
3. (Equality.) If in 2 the varieties `X` and `Y` are smooth connected projective complex varieties, and `X` and all components of intersections of components of `D_X` are smooth over the complement of `D_Y`, then equality holds.

**History, as told in the papers.** The question is Iitaka's, the orbifold form Campana's, and the conjecture on equality Popa's. Subadditivity was known in many cases: among others by Kawamata for bases of dimension one and for fibres with good minimal models, by Viehweg for bases of general type, by Kollar for fibres of general type, by Birkar for total dimension at most six, by Cao and Paun and by Hacon, Popa and Schnell for bases that are
abelian varieties, by Cao for projective klt pairs over surfaces, by Kovacs and Patakfalvi for logarithmic pairs with fibres of log general type, by Hashizume for fibres whose log canonical divisor is abundant, by Maehara for bases of log general type (with another proof by Fujino), by Campana for orbifold bases of general type, and by Wang for klt Kaehler pairs over complex tori. Two earlier preprints state general inequalities without boundary: Tsuji (2010) states ordinary subadditivity, and Maehara (first posted in 2009, cited in the version of 2010) an inequality that also involves the variation of the family. The paper says that it uses neither of the two statements; it does not judge their proofs. Maehara's preprint is not the source of the theorem of Maehara on bases of log general type named above. We have not opened these works. For equality there were results under further hypotheses: the upper bound by Popa and Schnell for smooth projective families if the conjecture of Campana and Peternell holds (see `kodaira-dimension-dominates-that-of-divisors`), by Fujino and Fujisawa and by Park for bases of nonnegative logarithmic Kodaira dimension under conditions on the fibres of the Iitaka fibration of the base, and additivity by Campana for smooth families whose fibres have semiample canonical bundles, or, with a theorem of Taji, good minimal models.

**What it gives us.** The first paper says that its result without boundary is used, with other arguments, in the proof of log abundance; see `log-abundance-holds-in-characteristic-zero`. No other page here depends on it yet.

**Not said.** Part 3 is not claimed for singular pairs or for families with singular fibres outside the boundary. A bound for the numbers of sections in single degrees is not part of the statement above.
