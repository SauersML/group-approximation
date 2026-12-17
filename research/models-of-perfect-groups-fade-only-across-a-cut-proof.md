---
rg: 2
id: models-of-perfect-groups-fade-only-across-a-cut-proof
kind: route
title: "The estimate a <= K a^2 + C_0 D holds locally in the position F, nested intervals turn it into a <= C (D + k/t), and then a sharp cut costs no more than a smooth one"
target: models-of-perfect-groups-fade-only-across-a-cut
requires: []
---

**0. Constants.** As `G` is perfect, each `x` in `X` is a product of at most `m` commutators `[u, v]`, where `u, v` are words of length at most `q` in the generators. Fix such expressions, with `m, q >= 1`. Written in the free group, `x` is this product times at most `C_0` conjugates of relators or their inverses. Put `K = 2 m q^2` and `r = 1/(2K)`. Below, `C_1, C_2, ...` depend only on the presentation and these choices.

*Smooth cuts.* Let `f` be a smooth function on the line that is 0 on the left, 1 on the right and changes only on an interval of length `s`, a rescaled copy of one fixed function. Then `||[f(F), U_x]|| <= C_1 k/s`, by writing `f(F)` as a Fourier integral.

**1. A local estimate.** For an interval `J` put `a(J) = max_x ||(U_x - 1) 1_J(F)||`. Let `J'` be `J` with a margin `s` added on both sides, and suppose that `J'` lies in `I`. Then

    a(J) <= K a(J')^2 + C_0 D + C_2 k/s.

*Proof.* We may assume `k <= s`, because `a(J) <= 2`. Let `p = phi(F)`, where `phi` is 1 on `J`, 0 outside `J'`, between 0 and 1, and changes as above on the two margins. Then `p` commutes with each word that occurs here up to a constant times `k/s`. We call such terms errors.
- *Words.* For unitaries, `(uv - 1)p = u(v - 1)p + (u - 1)p` and `(u^-1 - 1)p = -u^-1 (u - 1)p`. So `||(u - 1)p|| <= q a(J')` for each word `u` of length at most `q`.
- *Commutators.* `[u,v] - 1 = ((u-1)(v-1) - (v-1)(u-1)) u^-1 v^-1`. Multiply by `p^2` on the right and move `p^2` to the left past `u^-1 v^-1`, and then one `p` past the factor next to it. So `||([u,v] - 1) p^2|| <= 2 q^2 a(J')^2` plus an error.
- *Conjugates of relators.* `||(g w g^-1 - 1)p|| = ||(w - 1) g^-1 p|| <= ||(w - 1)p||` plus an error, and this is at most `D` plus an error. The same holds for `w^-1`.

By the first identity in "Words", the bounds for the factors of a product add up. So `||(U_x - 1)p^2|| <= K a(J')^2 + C_0 D` plus an error. As `p = 1` on `J`, this bounds `a(J)`.

**2. Nested intervals.** Let `J = J_0` be the middle third of `I`, and let `J_(i+1)` be `J_i` with the margin `s_i = (t/12)(3/4)^i` on both sides. The margins add up to `t/3`, so all `J_i` lie in `I`. By assumption `a(J_(i+1)) <= a(I) <= 1/(2K)`, so `K a(J_(i+1))^2 <= a(J_(i+1))/2`. By step 1, for each `n`,

    a(J) <= 2^(-n) a(I) + sum over i < n of 2^(-i) (C_0 D + C_2 k/s_i).

The sum of all `2^(-i)/s_i` is `(12/t)` times the sum of `(2/3)^i`, that is, `36/t`. Let `n` go to infinity:

    a(J) <= 2 C_0 D + 36 C_2 k/t.

This is the first conclusion.

**3. The sharp cut.** Let `c` lie in `J`, let `P` be the spectral projection of `F` for `[c, infinity)`, and let `f` be a smooth cut that changes only inside `J`. The function `g = 1_[c, infinity) - f` vanishes outside `J` and is at most 1 in absolute value. So

    [g(F), U_x] = g(F) 1_J(F) (U_x - 1) - (U_x - 1) 1_J(F) g(F).

Both terms have norm at most `a(J)`; for the first one use `U_x^* - 1 = -U_x^* (U_x - 1)`. So `||[P, U_x]|| <= 2 a(J) + 3 C_1 k/t`. With step 2 this is the second conclusion.

**4. The two sides.** Let `e = max_x ||[P, U_x]||`. If `e` isn't below 1/2, there is nothing to prove, for `C'` large enough. Otherwise `A_x = P U_x P` satisfies `A_x A_x^* = P - P U_x (1 - P) U_x^* P`, which is within `e^2` of `P`, and the same for `A_x^* A_x`. So on `PH` the operator `A_x` has a unitary part `V_x`, with `||V_x - A_x|| <= e^2`. As `||(1 - P) U_x P|| <= e`, we get `||(V_x - U_x)P|| <= 2e`, and the same for the inverses. The other side is treated in the same way. So `U` is within `4e` of the direct sum.

The `V_x` keep `PH`. So for a relator `w` of length `l`, `||w(V) - 1|| <= ||(w(U) - 1)P|| + 2 l e`. Only the relations on `PH` are used. QED

**Perfect normal subgroups.** Let `N` be a perfect normal subgroup of a finitely presented group `G`, and let it be the normal closure of a finite set `Y`. Steps 1 and 2 hold for `b(J) = max over Y of ||(y(U) - 1) 1_J(F)||` instead of `a(J)`, with the constants of `perfect-groups-cannot-be-deformed-from-trivial-proof`. The assumption changes too: only `b(I) <= 1/(2K)` is needed, and the generators of `G` may be far from 1 on `I`. One more error appears, from the conjugators: `||(g y g^-1 - 1)p|| <= ||(y(U) - 1)p||` plus an error. For Thompson's `F` one takes `N = F'`, the normal closure of one commutator `[x_0, x_1]`. Step 3 needs that the generators of `G` themselves are near 1, so it isn't covered.
