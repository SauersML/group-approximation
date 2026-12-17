---
rg: 2
id: l1-newton-repair-gives-matricial-stability-proof
kind: route
title: "Newton's method on the logarithms of the relators, with the formula from the group ring as approximate inverse"
target: l1-newton-repair-gives-matricial-stability
requires: []
---

All constants depend only on the presentation, `I`, `B`, `D` and `E`, not on `n`.

**1. Linearization.** Let `ε = max ||r(u) - 1||` be small and `y_r = log r(u)`, so `||y_r|| ≤ 2ε`. For each `g` in `G` that occurs in `J`, `B`, `D`, `E` or `Q` choose a word `g'` and let `g` act on `M_n` by `Ad(g'(u))`. Two words for the same `g` differ by an element of `N`, a fixed product of conjugates of relators, so their actions differ by at most `Cε` in norm. The same holds for the action of a product against the product of the actions. For skew-adjoint `x_s` put `u'(s) = exp(x_s) u(s)`. Moving all factors `exp(x_s)` in `r(u')` to the left gives, by the rules of the Fox calculus,

    log r(u') = y_r + (Jx)_r + O(ε^2 + ε|x| + |x|^2),      |x| = max ||x_s||.

**2. Identities.** An element of `I` is a product of conjugates of relators and inverses that is 1 in `F`, so its value at `u` is exactly 1. The logarithm of a product of matrices near 1 is the sum of the logarithms up to a quadratic error. So `By = O(ε^2)`.

**3. One step.** Put `x = -Dy`. It is skew-adjoint, since `D` is real and `Ad` preserves skew-adjoint matrices, and `|x| ≤ Cε`. By (H)

    y + Jx = y - JDy + O(ε^2) = EBy + Qy + O(ε^2),

which has norm at most `|y|/2 + Cε^2`. So the new error satisfies `|y'| ≤ |y|/2 + C|y|^2`, and for small `ε` this is at most `(3/4)|y|`.

**4. Limit.** Repeat. The errors fall geometrically and the generators move by at most `C(3/4)^k ε` in step `k`, so the tuples converge in `U(n)^S`. The limit satisfies all relators and lies within `C'ε` of `u`.

**5. Not MF.** Let `G` have no nontrivial finite-dimensional unitary representation. Then every tuple with error `ε ≤ ε_0` lies within `C'ε` of the trivial one. So in every sequence of near-representations with errors going to 0 every element of `G` goes to 1. If `G` is not trivial, it is not MF. QED
