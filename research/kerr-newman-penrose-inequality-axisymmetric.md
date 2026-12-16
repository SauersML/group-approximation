---
rg: 2
id: kerr-newman-penrose-inequality-axisymmetric
kind: claim
title: Kerr-Newman Penrose inequality m^2 >= A/(16 pi) + Q^2/2 + pi(Q^4 + 4J^2)/A for axisymmetric electrovacuum exteriors with positive energy, zero ADM momentum, Coulomb fields at infinity and one outermost area-minimizing horizon of area A >= 4 pi (Q^4 + 4J^2)^(1/2); with J the ADM angular momentum it can fail when the fields are only O(r^(-2)) (OpenAI)
---

**ESTABLISHED (literature import)** by `kerr-newman-penrose-inequality-axisymmetric-citation`. The result is OpenAI's, not ours.

**The data.** `Omega` is diffeomorphic to `R^3` minus an open ball, with boundary a sphere `S`; `g` is a Riemannian metric, complete with `S` included, `K` a symmetric covariant 2-tensor, and `e`, `b` the electric and the magnetic field, all smooth up to `S` and invariant under a smooth effective action of the circle that is the rotation about the third axis near infinity, with
generator `eta`. The source-free constraints hold:

`R_g + (tr K)^2 - |K|^2 = 2 (|e|^2 + |b|^2)`, `div(K - (tr K) g) = 2 e x b`, `div e = div b = 0`.

At infinity `g - delta = O_4(r^(-1))` and `K = O_3(r^(-3))`, with `O_j` as on `spacetime-penrose-inequality-for-enclosing-area`. The energy and momentum densities are integrable, all limits exist and are finite, the ADM momentum is zero, and `m` is the ADM energy, `m > 0`. `J` is the ADM angular momentum, the limit of `(1/(8 pi))` times the integral of `(K - (tr K) g)(nu, eta)` over large spheres; `Q_e` and `Q_b` are the
charges at infinity, and `Q^2 = Q_e^2 + Q_b^2`. On `S`, with the normal towards the end, `H + tr_S K = 0`; no compact smooth embedded enclosing surface in the interior has `H + tr K <= 0` everywhere; and `S` has the least area `A` among all enclosing cuts, which need not be symmetric. Finally `A >= 4 pi (Q^4 + 4 J^2)^(1/2)`.

**Theorem.** If moreover `e = Q_e x/r^3 + O_3(r^(-3))` and `b = Q_b x/r^3 + O_3(r^(-3))`, then

`m^2 >= A/(16 pi) + Q^2/2 + pi (Q^4 + 4 J^2)/A`.

If `A > 4 pi (Q^4 + 4 J^2)^(1/2)` and equality holds, then the data are induced on a smooth spacelike slice of the exterior of the subextremal Kerr--Newman spacetime with parameters `m, J, Q_e, Q_b`, up to `S`, which is a section of the future horizon or the bifurcation sphere. Conversely all such slices that satisfy the hypotheses give equality.

Under this condition on the fields, `J` is also the total angular momentum of `S`, with its electromagnetic part.

**Theorem** (second paper). If the fields are only `O_3(r^(-2))`, the inequality can fail: there are such data with both fields different from zero, `tr K = 0`, `Q_e = Q_b = 0`, `A > 8 pi |J|` and `m^2 < A/(16 pi) + 4 pi J^2/A`. There are also such data with equality that are not induced on any smooth spacelike slice of the Kerr--Newman spacetime with the same parameters.

**What it does not say.** The counterexamples are for the ADM angular momentum `J` at infinity, without an electromagnetic term. The theorem is for one horizon component and zero ADM momentum; the condition `A >= 4 pi (Q^4 + 4 J^2)^(1/2)` is a hypothesis. Nothing is claimed without the axial symmetry, and equality is not classified for `A = 4 pi (Q^4 + 4 J^2)^(1/2)`.

Source: OpenAI, *The Kerr–Newman Penrose Inequality for Axisymmetric Electrovacuum Exteriors*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-Kerr-Newman-Penrose-Inequality-for-Axisymmetric-Electrovacuum-Exteriors-October-5-2026

Source: OpenAI, *Electromagnetic tails and the Kerr–Newman Penrose inequality*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Electromagnetic-tails-and-the-Kerr-Newman-Penrose-inequality-October-5-2026
