---
rg: 2
id: central-commutator-families-have-a-sos-gap-proof
kind: route
title: Split by the central idempotent of the commutator; on both parts the two-element form is a sum of squares
target: central-commutator-families-have-a-sos-gap
requires: []
---

Commutators are `[g,h] = g h g^(-1) h^(-1)`. A nonnegative multiple of an element `xi* xi` is again of this form.

**Two elements.** Each `P_i` is self-adjoint and idempotent. Fix `i != j` and write `x = h_i`, `y = h_j`, `X = P_i`, `Y = P_j`, `z = [x,y]`. So `xy = zyx`, and `z` commutes with `x` and `y`. Then `x y^n = z^n y^n x` for all `n`, and `n = p` gives `z^p = 1`. Put `Z = p^(-1) sum_(r<p) z^r`. This is a self-adjoint idempotent that commutes with `X` and `Y`.

(a) `ZXY = ZYX`, because `Zz = Z` gives `Zxy = Zyx`.

(b) `(1-Z) YXY = q^2 (1-Z) Y`. Indeed `YXY = p^(-1) sum_(n<p) Y x^n Y`. The term with `n = 0` is `Y`. For `0 < n < p` put `w = Y x^n Y`. From `x^n y = z^n y x^n` we get `Y x^n y = z^n Y x^n`, so `w = Y x^n y Y = z^n w`. Since `n` is invertible mod `p` and `z^p = 1`, this gives `zw = w`. So `Zw = w` and `(1-Z)w = 0`.

Let `N = X + Y` and `K = 1 + q - N`. Since `N^2 = N + XY + YX`,

```text
D_ij = 2 - 3N + N^2 + q(2-N) = (2-N)(1+q-N) = K^2 + (1-q) K.
```

*On `Z`.* By (a), `ZX` and `ZY` commute. So

```text
Z D_ij = 2 Z ((1-X)(1-Y))* ((1-X)(1-Y)) Z + q Z(1-X)Z + q Z(1-Y)Z,
```

a sum of squares, because `1-X` and `1-Y` are self-adjoint idempotents.

*On `1-Z`.* We have `(1+q)K = K^2 + KN` and `KN = (1+q)N - N^2 = qN - XY - YX`. With `zeta = X - q^(-1) XY`, (b) gives

```text
q (1-Z) zeta* zeta (1-Z) = q (1-Z) (X - q^(-1)XY - q^(-1)YX + q^(-2)YXY) (1-Z)
                         = (1-Z) (qX + qY - XY - YX) (1-Z) = (1-Z) KN (1-Z).
```

So `(1-Z)K = (1+q)^(-1) (1-Z)(K^2 + q zeta* zeta)(1-Z)`. As `q < 1`, `(1-Z)D_ij = (1-Z)(K^2 + (1-q)K)` is a sum of squares. Adding the two parts shows that `D_ij` is one.

**All elements.** Since `(1-P_i)^2 = 1-P_i`,

```text
T^2 = T + sum_(i<j) ((1-P_i)(1-P_j) + (1-P_j)(1-P_i)),
```

so the sum of the `D_ij` over `i < j` is `T^2 - T + (m-1)q T`. QED

## Lean

Proved in Lean in the folder `palomar-packages/older/stw-x1`, as part of a stand-alone package (run 49740348459; axioms `propext`, `Classical.choice`, `Quot.sound`).
