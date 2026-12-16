---
rg: 2
id: linear-systems-as-yes-no-games-proof
kind: route
title: Four sums of four unitaries have total size at most 8, with equality only if the equation holds
target: linear-systems-as-yes-no-games-with-unit-payments
requires: [linear-system-of-232-equations-separates-quantum-models]
---

**One equation.** Let `a, b, c` be symmetries in an algebra with a faithful tracial state `τ`, let `s = ±1`, and let `T_0, ..., T_3` be as in the claim with `a, b, c` for `X_i, X_j, X_k`. The four rows of signs `(1,-1,-1,-1)`, `(-1,1,-1,-1)`, `(-1,-1,1,-1)`, `(-1,-1,-1,1)` form a matrix with orthogonal columns. So the mixed terms cancel in the sum of the squares:

    T_0^2 + T_1^2 + T_2^2 + T_3^2 = 4(1 + a^2 + b^2 + c^2) = 16.

For symmetries `Y_0, ..., Y_3` we have `τ(Y_pT_p) ≤ τ(|T_p|)`, with equality for `Y_p = sgn(T_p)`. Let `f = Σ_p τ(|T_p|)`. Then

    Σ_p τ((|T_p| - 2)^2) = 16 - 4f + 16 = 4(8 - f).      (1)

So `f ≤ 8`.

Put `D_p = T_p^2 - 4`. Multiplying out,

    D_0 = -2s(a+b+c) + {a,b} + {a,c} + {b,c},     D_1 = -2sa + 2s(b+c) - {a,b} - {a,c} + {b,c},

with `{x,y} = xy + yx`. So

    E_a := {b,c} - 2sa = (D_0 + D_1)/2,                   (2)

and in the same way `E_c := {a,b} - 2sc = (D_0 + D_3)/2`.

**With numbers.** Let `f ≥ 8 - η`. As `|T_p| ≤ 4`, we have `|D_p|_2 = |(|T_p| - 2)(|T_p| + 2)|_2 ≤ 6 | |T_p| - 2 |_2`. By (1), `| |T_0| - 2 |_2 + | |T_1| - 2 |_2 ≤ 2^{1/2}(4η)^{1/2}`. So `|E_a|_2 ≤ 3·2^{1/2}·2η^{1/2} = 6(2η)^{1/2}`, and the same holds for `E_c`.

Compute `{b,{b,c}}` twice. Directly it is `2c + 2bcb`. With `{b,c} = 2sa + E_a` and `{a,b} = 2sc + E_c` it is `4c + 2sE_c + {b,E_a}`. So `bcb - c = sE_c + {b,E_a}/2`, and

    |bc - cb|_2 = |bcb - c|_2 ≤ |E_c|_2 + |E_a|_2 ≤ 12(2η)^{1/2}.

Finally `bc - sa = E_a/2 + (bc - cb)/2`. The first term is self-adjoint and the second is anti-self-adjoint, so the squares of their 2-norms add:

    |bc - sa|_2^2 = |E_a|_2^2/4 + |bc - cb|_2^2/4 ≤ 18η + 72η = 90η.

By symmetry the same holds for `ac - sb` and `ab - sc`.

**Equality.** If `f = 8`, this holds with `η = 0`, so `bc = sa`. The adjoint is `cb = sa`, so `b` and `c` commute, and by symmetry `a, b, c` commute and `abc = s`. Conversely, if `a, b, c` commute and `abc = s`, then `bc = sa`, `ac = sb`, `ab = sc`. So `D_0 = -2s(a+b+c) + 2s(a+b+c) = 0` and `D_1 = -2sa + 2s(b+c) - 2sc - 2sb + 2sa = 0`, and in the same way `D_2 = D_3 = 0`. So `|T_p| = 2` for all `p`, and `f = 8`.

**The claim.** Item 3 is the estimate above: if the sum over all equations is at least `8m - η`, each equation has `f ≥ 8 - η`, because the others have at most 8. Item 1 is the bound `f ≤ 8` and the case of equality. For item 2, `v_inf` is attained in some algebra (take a tracial ultraproduct of a maximizing sequence), and in the same way `v_fin` is attained in a tracial ultraproduct of matrix algebras. Conversely, symmetries in such an ultraproduct lift to symmetries in the matrix algebras (lift to self-adjoint elements and apply the sign function), so no value there is larger than `v_fin`. With item 1 this gives item 2. Item 4 is item 2 for the system with 414 equations: it has a solution in the von Neumann algebra of `2V` and none in a tracial ultraproduct of matrix algebras. And `8·414 = 3312`. ∎
