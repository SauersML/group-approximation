---
rg: 2
id: gersten-conjecture-in-k-theory-fails-integrally
kind: claim
title: "For some two-dimensional regular local ring the K-theory of the ring does not embed in that of its fraction field (OpenAI)"
---
**ESTABLISHED (literature import)** by `gersten-conjecture-fails-integrally-via-openai`. The theorem is due to
OpenAI, [*An integral degree-three Gersten counterexample*](https://github.com/openai/math/tree/main/preprints/An-Integral-Degree-Three-Gersten-Counterexample-September-26-2026), 26 September 2026.

Another example, in degree five, is in OpenAI, [*An integral counterexample to Gersten's conjecture*](https://github.com/openai/math/tree/main/preprints/An-Integral-Counterexample-to-Gerstens-Conjecture-September-25-2026), 25 September 2026.

**In plain words.** Algebraic K-theory measures the linear algebra over a ring. Gersten expected that for the best local rings nothing
gets lost if one passes from the ring to its field of fractions. If the ring mixes characteristic zero and characteristic five in a
twisted way, something can get lost.

**Statement.** There is a two-dimensional regular local domain `A` of mixed characteristic `(0, 5)` such that `K_3(A) -> K_3(Frac A)` is not
injective. There is another one for which `K_5(A) -> K_5(Frac A)` is not injective. Gersten's conjecture says that a longer
sequence, which starts with this map and goes on with the K-theory of residue fields, is exact. So for integral K-theory it does not
hold for every regular local ring. Both rings are explicit. In degree three, `A` is the local ring of the curve
`(X - Z)^5 - X Y^4 + Y^5 + zeta Z^5 = 0` over `Z_5[zeta]` at the point `[0 : 0 : 1]` of its special fibre, where `zeta` is a primitive
fifth root of unity. In degree five, `A` is the localization of `V[x, y]/(5 + x^4 + y^4)` at `(5, x, y)`, where `V` is the ring of
integers of the unramified extension of `Q_5` of degree eight.

**History, as told in the papers.** Quillen formulated the conjecture for all regular local rings and proved it for those of finite type
over a field; Panin proved it for all that contain a field. With finite coefficients it holds for unramified regular local
rings (Skalit) and for smooth ones over a discrete valuation ring (Geisser and Levine). Feld had an example with coefficients mod
three, in degree two, where the integral map is injective; the paper on degree five calls it a close predecessor of its method. A
preprint of S. Mochizuki (2020) states a vanishing theorem that contradicts the example in degree five. An appendix there shows that a
step in its proof fails.

**What it gives us.** No page here depends on it yet. It has nothing to do with Gersten's conjecture on one-relator groups, which is on
`one-relator-groups-without-bs-are-hyperbolic` and is true.

**Not said.** Both rings are ramified (`5` lies in the square of the maximal ideal). The conjecture with rational coefficients is not
decided, nor the smooth case with integral coefficients. The papers do not determine the smallest degree, nor the order
of the classes that get lost.
