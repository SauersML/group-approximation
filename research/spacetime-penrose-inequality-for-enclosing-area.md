---
rg: 2
id: spacetime-penrose-inequality-for-enclosing-area
kind: claim
title: Spacetime Penrose inequality in every dimension n >= 3 - one-ended asymptotically flat data with the dominant energy condition have ADM mass m >= (1/2)(A/omega)^((n-2)/(n-1)), A > 0 the least area enclosing the weakly future trapped boundary (OpenAI)
---

**ESTABLISHED (literature import)** by `spacetime-penrose-inequality-for-enclosing-area-citation`. The result is OpenAI's, not ours.

Let `n >= 3`, and let `omega` be the area of the unit sphere of dimension `n-1`. An *exterior* is a smooth connected orientable `n`-manifold `Omega` with nonempty compact smooth boundary `S`, a Riemannian metric `g`, complete with `S` included, and
a symmetric covariant 2-tensor `K`, both smooth up to `S`; outside a compact set `Omega` is a single end with coordinates `x`, `|x| > R_0`; put `r = |x|`. Put `2 mu = R_g + (tr K)^2 - |K|^2` and `J = div(K - (tr K) g)`. Assume

- the dominant energy condition `mu >= |J|`, with `mu` and `|J|` integrable,
- that the limits defining the ADM energy `E` and the ADM momentum `P`, with the factors `1/(2(n-1) omega)` and `1/((n-1) omega)` in front of the flux integrals, exist and are finite,
- that `S` is *weakly future trapped*: on every component `H + tr_S K <= 0`, where `H` is the mean curvature of `S` for the normal towards the end and `tr_S K` is the trace of `K` along `S`.

Let `A(S)` be the infimum of the `g`-areas of all enclosing cuts. An *enclosing cut* is the full boundary, compact, smooth, embedded and two-sided, of a connected region `D` in `Omega` that is closed in `Omega`, has its interior in the interior of `Omega` and contains the far part of the end.
All its components count, also the parts that lie on `S`; for `D = Omega` it is `S`. It need not be connected or trapped. `O_j(r^(-a))` means that every coordinate derivative of order `l <= j` is at most a constant times `r^(-a-l)`.

**Theorem.** Let `g - delta = O_6(r^(-q))` and `K = O_5(r^(-1-q))` for some `q` with `(n-2)/2 < q < n-2`, and let `A(S) > 0`. Then `E > |P|`, and the mass `m = (E^2 - |P|^2)^(1/2)` satisfies

`m >= (1/2) (A(S)/omega)^((n-2)/(n-1))`.

The constant and the exponent are sharp for every `n`. For `n = 3` the bound is `m >= (A(S)/(16 pi))^(1/2)`.

**Theorem** (dimensions three and four). For `n = 3` and `n = 4` the decay `g - delta = O_2(r^(-q))`, `K = O_1(r^(-1-q))` with `q > (n-2)/2` is enough, and `A(S) > 0` is a conclusion. The paper of 5 October 2026 has versions for one chosen end of data with finitely many ends, each with its own class of cuts.

**Theorem** (equality; second paper). In the first theorem let `S` be connected with `H + tr_S K = 0` and with `Area(S) <= Area(Gamma)` for every enclosing cut `Gamma`, and suppose that no compact smooth embedded two-sided enclosing hypersurface in the interior of `Omega` has `H + tr K <= 0` everywhere. If the inequality is
an equality, then `Omega`, with `S`, is a smooth spacelike hypersurface in the regular extension of one exterior of the Schwarzschild--Tangherlini spacetime of mass `m` (the coefficient of `-dt^2` is `1 - 2m/r^(n-2)`), with `g` as induced metric and `K` as second fundamental form; `S` is a full section of its future horizon or
the bifurcation sphere. Conversely every smooth spacelike hypersurface with interior in this exterior, with boundary such a section or the bifurcation sphere and with its end going to spatial infinity, that satisfies the hypotheses gives equality.

**The Bondi mass** (last paper; `n = 3`). Let `(Omega, S, g, K)` be complete with one end that is hyperboloidal in the class of Cha, Khuri and Sakovich, with the dominant energy condition and `S` weakly future trapped. If `E_B > |P_B|` and `A(S) > 0`, then `m_B >= (A(S)/(16 pi))^(1/2)`. Here `(E_B, P_B)` is the charge computed from the expansion of the data at infinity and `m_B = (E_B^2 - |P_B|^2)^(1/2)`; no spacetime development is assumed.

**What it does not say.** `A(S)` is the least enclosing area, not the area of `S`. With the area of the apparent horizon itself the inequality is false: Ben-Dov (2004) has an example in dimension three with area larger than `16 pi m^2`, and Carrasco and Mars (2010) have examples for generalized apparent horizons.
The theorems are about initial data; they say nothing about the evolution, about cosmic censorship, or about the region behind `S`. Not covered by these papers: several ends for `n >= 5`, and equality for `n >= 4` when `S` has several components. The weaker decay for `n >= 5` is not in these papers either; it is the case of zero electric field on `charged-spacetime-penrose-inequality`.

Source: OpenAI, *The spacetime Penrose inequality and enclosing area*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/The-spacetime-Penrose-inequality-and-enclosing-area-September-27-2026

Source: OpenAI, *Equality and rigidity in the spacetime Penrose inequality*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Equality-and-rigidity-in-the-spacetime-Penrose-inequality-September-27-2026

Source: OpenAI, *Conformal flow and the Riemannian Penrose inequality with minimizing frontiers*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Conformal-flow-and-the-Riemannian-Penrose-inequality-with-minimizing-frontiers-September-27-2026

Source: OpenAI, *Boundary graph deformations for the spacetime Penrose inequality*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Boundary-graph-deformations-for-the-spacetime-Penrose-inequality-September-27-2026

Source: OpenAI, *Spacetime Penrose inequalities: enclosing area, charge, and rigidity*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Spacetime-Penrose-inequalities-enclosing-area-charge-and-rigidity-October-5-2026

Source: OpenAI, *Area-controlled end replacement and the Bondi–Penrose inequality in the CKS class*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Area-controlled-end-replacement-and-the-Bondi-Penrose-inequality-in-the-CKS-class-September-27-2026
