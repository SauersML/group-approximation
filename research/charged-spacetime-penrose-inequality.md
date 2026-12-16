---
rg: 2
id: charged-spacetime-penrose-inequality
kind: claim
title: Charged spacetime Penrose inequality - one-ended asymptotically flat data with the dominant energy condition for the uncharged matter and weakly trapped boundary have m >= |Q|, and the least enclosing area is at most that of the Reissner-Nordstrom horizon with the same m and Q; dimension three with electric and magnetic charge, dimension n >= 4 with electric charge (OpenAI)
---

**ESTABLISHED (literature import)** by `charged-spacetime-penrose-inequality-citation`. The result is OpenAI's, not ours.

Let `(Omega, S, g, K)` be an exterior with one asymptotically flat end, and let `mu`, `J`, `E`, `P`, `omega` and the least enclosing area `A(S)` be as on `spacetime-penrose-inequality-for-enclosing-area`; `mu` and `|J|` are integrable and the limits below exist and are finite. On each component of `S` one of the two conditions
`H + tr_S K <= 0` and `H - tr_S K <= 0` holds throughout.

**Dimension three.** Let `e` and `b` be the electric and the magnetic field, vector fields on `Omega`, smooth up to `S`, with `div e = div b = 0`. Assume the dominant energy condition for the matter without the field,

`mu - (|e|^2 + |b|^2) >= |J - 2 (e x b)|`,

and the decay `g - delta = O_2(r^(-q))`, `K = O_1(r^(-1-q))` for some `q > 1/2`, and `e, b = O_1(r^(-2))`. Let `4 pi Q_E` and `4 pi Q_B` be the fluxes of `e` and `b` at infinity, `Q = (Q_E^2 + Q_B^2)^(1/2)`, and `r_A = (A(S)/(4 pi))^(1/2)`.

**Theorem.** `A(S) > 0`, `E > |P|`, and for `m = (E^2 - |P|^2)^(1/2)`

`m >= Q` and `r_A <= m + (m^2 - Q^2)^(1/2)`.

For `r_A > Q` this says `m >= (r_A + Q^2/r_A)/2`; for `r_A <= Q` it says only `m >= Q`.

**Theorem** (equality). Let `S` be connected with `H + tr_S K = 0` and with least area among all enclosing cuts, and suppose that no enclosing surface in the interior of `Omega` has `H + tr K <= 0` everywhere. If `m > Q` and `r_A = m + (m^2 - Q^2)^(1/2)`, then `(g, K, e, b)` is
induced on a spacelike slice, smooth up to `S`, of the Reissner--Nordström spacetime with mass `m` and charges `Q_E`, `Q_B`; `S` is a full section of its future horizon or the bifurcation sphere. The matter without the field is zero.

**Dimension `n >= 4`** (second paper; electric field only). Let `e` be a vector field, smooth up to `S`, with `div e = 0` and `e = O_1(r^(-(n-1)))`, normalized so that the matter without the field has `2 mu_m = R_g + (tr K)^2 - |K|^2 - (n-1)(n-2) |e|^2`, and assume `mu_m >= |J|`. Let `g - delta = O_2(r^(-q))` and
`K = O_1(r^(-1-q))` with `q > (n-2)/2`, let `omega Q` be the flux of `e` at infinity, and `X = (A(S)/omega)^((n-2)/(n-1))`.

**Theorem.** `A(S) > 0`, `E > |P|`, `m >= |Q|` and `X <= m + (m^2 - Q^2)^(1/2)`. For `e = 0` this is the bound `m >= X/2` without charge, for every `n >= 4`. Under the same conditions on `S` as above, equality with `m > |Q|` holds only for slices of the Reissner--Nordström--Tangherlini spacetime with parameters `m` and `Q`.

**What it does not say.** For `r_A < Q` the inequality `m >= (r_A + Q^2/r_A)/2` is not claimed. Equality is not classified for `m = Q` or for boundaries with several components. In dimension at least four no magnetic field is treated, and that part rests on the inequality without charge on
`spacetime-penrose-inequality-for-enclosing-area`, which the paper takes as a premise; the paper for dimension three applies it too.

Source: OpenAI, *The spacetime Penrose inequality with charge and original-data rigidity*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-spacetime-Penrose-inequality-with-charge-and-original-data-rigidity-October-5-2026

Source: OpenAI, *A Charged Reduction of the Spacetime Penrose Inequality in Spatial Dimensions at Least Four*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-Charged-Reduction-of-the-Spacetime-Penrose-Inequality-in-Spatial-Dimensions-at-Least-Four-October-5-2026

Source: OpenAI, *Spacetime Penrose inequalities: enclosing area, charge, and rigidity*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Spacetime-Penrose-inequalities-enclosing-area-charge-and-rigidity-October-5-2026
