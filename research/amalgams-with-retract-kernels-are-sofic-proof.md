---
rg: 2
id: amalgams-with-retract-kernels-are-sofic-proof
kind: route
title: Derived subgroups of the kernels give compatible amenable quotients, and the retractions keep the edge group separated
target: amalgams-with-retract-kernels-are-sofic
requires:
  - elek-szabo-amalgams-over-amenable-subgroups-are-sofic
---
Notation as in the target. Let `r : U -> R` be a retraction. All statements are proved for `V`; the same
proofs work for `V'`.

**Step 1: `U^(n) ∩ E = R^(n)`.** Since `R <= U`, `R^(n) <= U^(n) ∩ E`. Conversely let `x` be in
`U^(n) ∩ E`. Then `x` is in `U ∩ E = R`, so `x = r(x)`, and `r(U^(n)) <= R^(n)`. So `x` is in `R^(n)`.

**Step 2: the quotients.** `U^(n)` is characteristic in `U`, hence normal in `V`. The group `V/U^(n)` is an
extension of the amenable group `V/U` by the solvable group `U/U^(n)`, so it is amenable. `R = U ∩ E` is normal
in `E`, so `R^(n)` is normal in `E`. By Step 1 the group `E/R^(n)` embeds in `V/U^(n)` and in `V'/U'^(n)`. So
`Gamma_n` is a genuine amalgam of amenable groups over an amenable group, and `V -> V/U^(n)`,
`V' -> V'/U'^(n)` induce a surjection `pi_n : Gamma -> Gamma_n`. By the theorem of Elek and Szabó,
`Gamma_n` is sofic.

**Step 3: separation of the edge group.** Claim: if `v` is in `V` and not in `E`, then `v` is not in `E U^(n)`
for all large `n`. The sets `E U^(n)` decrease with `n`, so suppose that `v` is in `E U^(n)` for every `n`.
Taking `n = 0`, write `v = e u` with `e` in `E` and `u` in `U`. Then `u` is not in `E`, and `u` is in `E U^(n)`
for every `n`. Write `u = e_n u_n` with `e_n` in `E` and `u_n` in `U^(n)`. Then `e_n = u u_n^(-1)` is in
`U ∩ E = R`, so `r(u) = e_n r(u_n)` and

`r(u)^(-1) u = r(u_n)^(-1) e_n^(-1) e_n u_n = r(u_n)^(-1) u_n`.

The right side is in `U^(n)`, because `r(u_n)` is in `R^(n) <= U^(n)`. This holds for every `n`, and `U` is
residually solvable, so `u = r(u)` is in `R <= E`. This is a contradiction.

**Step 4: every nontrivial element survives.** Let `g` in `Gamma` be nontrivial.

* If `g` is in `V`, then `g` is not in `U^(n)` for large `n`: either `g` is not in `U`, or `g` is in `U` and
  residual solvability applies. The vertex group `V/U^(n)` embeds in `Gamma_n`, so `pi_n(g)` is nontrivial. The
  same holds for `V'`.
* Otherwise `g = g_1 g_2 ... g_s` with `s >= 2` and letters alternately from `V` minus `E` and from `V'` minus
  `E`. By Step 3, for all large `n` no letter lies in `E U^(n)`, respectively `E U'^(n)`. This says that the
  image of each letter in its vertex group of `Gamma_n` lies outside the edge group `E/R^(n)`. So
  `pi_n(g_1) ... pi_n(g_s)` is a reduced word of length `s >= 2` in `Gamma_n`, and `pi_n(g)` is nontrivial.

**Step 5: conclusion.** Let `F` be a finite subset of `Gamma`. By Step 4 there is an `n` for which `pi_n` is
injective on `F`, since only finitely many elements `x^(-1) y` with `x, y` in `F`, `x` different from `y`, must
survive. Enlarge `F` first so that it contains the products needed in the definition of a sofic approximation.
Composing `pi_n` with sofic approximations of `Gamma_n` gives sofic approximations of `Gamma` on `F`. So
`Gamma` is sofic. No countability is assumed: the
theorem of Elek and Szabó is stated with the convention that a group is sofic if all its finitely generated subgroups are.
