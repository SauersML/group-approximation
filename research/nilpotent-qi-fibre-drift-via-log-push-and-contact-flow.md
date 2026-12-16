---
rg: 2
id: nilpotent-qi-fibre-drift-via-log-push-and-contact-flow
kind: route
title: Multiply on the left by a logarithm of the distance, or on the right by the distance in the centre; for the Heisenberg group integrate the contact field whose potential is x times the distance
target: nilpotent-qi-may-lose-fibres-logarithmically
requires:
  - rigid-cone-nilpotent-groups-qi-iff-isomorphic
---
Notation as in the target. We identify `N` with its Lie algebra by `exp`; `n_i` is the Lie algebra of `N_i`. In class 2 this means `zw = z + w + [z,w]/2`. We use the ball-box estimate (Theorem 2.3 in Xie's paper; for Carnot metrics it holds without the constant 1 on the right): with complements `W_i` of `n_(i+1)` in `n_i`,

(0) `|exp(q_1 + ... + q_s)| <= C (1 + |q_1| + |q_2|^(1/2) + ... + |q_s|^(1/s))` for `q_i` in `W_i`, the class of `z` in `N/N_2` has norm at most `C|z|`, and `|exp(q)| -> infinity` as `q -> infinity`.

## 1. The left push F

Let `a(z) = log(2+|z|)` and `F(z) = exp(a(z)v) z`. Take `z, w` with `|w| <= |z|`, and put `D = d(z,w)` and `c = a(z) - a(w) >= 0`. Since `|z| <= |w| + D`,

`c <= log(1 + D/(2+|w|))`, hence `c <= log(1+D)` and `c |w| <= D`.

Since `v` is in `n_(s-1)`, `[v,.]` has values in the centre `n_s` and vanishes on `n_2`. So `w^-1 exp(cv) w = exp(cv + c[v,w_1])`, where `w_1` is the class of `w` in `N/N_2`. Now `F(w)^-1 F(z) = w^-1 exp(cv) z = (w^-1 exp(cv) w) (w^-1 z)`, and by (0)

`|d(F(z),F(w)) - D| <= |exp(cv + c[v,w_1])| <= C (1 + c + (c + c|w|)^(1/s)) <= C (1 + log(1+D) + D^(1/s)) <= C (1 + D^(1/2))`.

By symmetry this holds for all `z, w`. In particular `F` is a quasi-isometric embedding.

*F is onto.* For `0 <= e <= 1` let `F_e(z) = exp(e a(z) v) z`. As above, `d(F_e(z),z) = |z^-1 exp(e a(z) v) z| <= C (1 + a(z) + (a(z) + a(z)|z|)^(1/s))`, which is at most `|z|/2` for large `|z|`. So this is a proper homotopy from the identity to `F`. Hence the continuous proper map `F` has degree 1 and is onto.

*Cosets.* The projection `N -> N/N_s` is Lipschitz and maps each coset of `N_s` to a point. So a set at finite Hausdorff distance from a coset of `N_s` has bounded image in `N/N_s`. The class of `v` in `n_1/n_s` is central and not 0. So for `n` in `N_s` the image of `F(zn)` in `N/N_s` has distance `|exp(log(2+|zn|) v)|` from the image of `z`, measured in `N/N_s`, and this is unbounded by (0).

*In class 2, F is not near a generalized affine map.* Xie notes that every generalized affine map has the form `S_g L_b A`, with an automorphism `A`, a left translation `L_b` and a shear `S_g`. Its first layer is `A_1 z_1 + b_1`, with a linear map `A_1`. On `N_2` this is constant, and `F(n)_1 = log(2+|n|) v_1` is not bounded, where `v_1`, the first layer of `v`, is not 0.

## 2. The right push E

`exp(V_2)` is central, so `E(w)^-1 E(z) = w^-1 z exp((|z|-|w|)u)`, and by (0) `|d(E(z),E(w)) - d(z,w)| <= C (1 + d(z,w)^(1/2))`. On the fibre `zN_2` the map is `zn -> zn exp(|zn|u)`. In the vector space `V_2` this is `n -> n + |zn|u`, and `|zn| = O(1 + |n|^(1/2))`, where `|n|` on the right is the norm in `V_2`. So it is proper and homotopic to the identity through proper maps, hence onto. So `E` is a quasi-isometry that maps each fibre onto itself.

Suppose that `d(E(z),S_g L_b A(z))` is bounded. The first layers are `z_1` and `A_1 z_1 + b_1`, so `A_1` is the identity. Since `V_2 = [V_1,V_1]` is central, `A` is the identity on `V_2`. Hence for `n` in `N_2` we have `S_g L_b A(n) = b n exp(g(b_1))`, and

`E(n)^-1 S_g L_b A(n) = b exp(g(b_1) - |n|u)`,

whose distance to 1 is unbounded by (0). This is a contradiction.

## 3. The contact flow on the Heisenberg group

Coordinates `(x,y,t)`, `X = d/dx - (y/2) d/dt`, `Y = d/dy + (x/2) d/dt`, `T = d/dt = [X,Y]`; `d` is the length metric for which `X, Y` are orthonormal. For a smooth function `p` let

`V = pT + (Yp)X - (Xp)Y`.

Then `[V,X] = -(XYp)X + (XXp)Y` and `[V,Y] = -(YYp)X + (YXp)Y`; the parts along `T` cancel. So the flow of `V` preserves the horizontal planes. If the four second derivatives are bounded by `M`, and `V` is complete, then the flow at time `e` changes the length of horizontal curves at most by the factor `exp(4M|e|)`. So it is biLipschitz for `d`.

Let `Q = 1 + (x^2+y^2)^2 + t^2`, `r = Q^(1/4) >= 1`, and `p = -x r`.

*The second derivatives are bounded.* `|x|, |y| <= r` and `|t| <= r^2`. `XQ = 4x(x^2+y^2) - yt` and `YQ = 4y(x^2+y^2) + xt` are `O(r^3)`, and the second horizontal derivatives of `Q` are `O(r^2)`. So the first horizontal derivatives of `r` are bounded and the second ones are `O(1/r)`. The second horizontal derivatives of `xr` are `2Xr + xXXr`, `Yr + xXYr`, `Yr + xYXr` and `xYYr`. All are bounded.

*V is complete.* `p = O(r^2)`, and `Xp`, `Yp` are `O(r)`. So `VQ = 2tp + (Yp)(XQ) - (Xp)(YQ)` is `O(r^4)`, and `|Vr| <= C r`. So `r` stays finite along each orbit for all times, and on the time interval `[0,1]` it is at least `e^(-C)` times its initial value.

Let `P` be the flow at time 1. It is a biLipschitz homeomorphism. In coordinates the flow is

`x' = Yp = -x Yr`, `y' = -Xp = r + x Xr`, `t' = p - (y/2) x' + (x/2) y'`.

*The centre.* On the plane `x = 0` we have `x' = 0`, `p = 0`, `t' = 0` and `y' = r = (1 + y^4 + t^2)^(1/4)`. So the orbit of `(0,0,t)` stays at `x = 0` and at height `t`, and after time 1 its second coordinate is at least `(1+t^2)^(1/4) >= |t|^(1/2)`.

*Every vertical line.* `x Xr = (4x^2(x^2+y^2) - xyt)/(4r^3) >= -r/8`, because `|xy| <= r^2/2` and `|t| <= r^2`. So `y' >= (7/8) r` everywhere. On the orbit of `(x_0,y_0,t)` during `[0,1]` we have `r >= e^(-C)|t|^(1/2)`. So the second coordinate of `P(x_0,y_0,t)` is at least `y_0 + c|t|^(1/2)` with a constant `c > 0`.

The projection `(x,y,t) -> (x,y)` is Lipschitz and constant on vertical lines. So `P` maps each vertical line to a curve at infinite Hausdorff distance from every vertical line.

## 4. The upper bound, and the quaternionic Heisenberg groups

Part 1 of `rigid-cone-nilpotent-groups-qi-iff-isomorphic` says `|f(zg)_1 - f(z)_1 - L g_1| <= K log(2+|g|)`. For `g = n` in `[G,G]` we have `n_1 = 0`. This is the bound.

The quaternionic Heisenberg group has `V_1 = H^m` and `V_2 = Im H`. Assumption (A) is a theorem of P. Pansu (Ann. of Math. 129 (1989), 1-60). For (B), over the complex numbers `V_1 = E ⊗ W` and `V_2 = S^2 E`, with `dim E = 2`, a symplectic space `W` of dimension `2m`, and `[e ⊗ h, e' ⊗ h'] = w(h,h') ee'` (the bracket is equivariant under `Sp(1) x Sp(m)`, and up to a factor this is the only equivariant map from `Λ^2(E ⊗ W)` to `S^2 E`). Let `v` be nonzero, `v = e_1 ⊗ h_1 + e_2 ⊗ h_2` with a basis `e_1, e_2` of `E` and `h_1` not 0. If `h_1, h_2` are linearly independent, there is `h'` with `w(h_1,h') = 1` and `w(h_2,h') = 0`; otherwise we may choose the basis so that `h_2 = 0`, and take `h'` with `w(h_1,h') = 1`. In both cases the image of `ad v` contains `e_1 E`, which has dimension 2. So (B) holds.

These groups have no Heisenberg group (of any dimension) as a direct factor: a non-central element `x` of such a factor has `ad x` of rank 1. Since `V_2` is central, `ad x = ad x_1` for the first layer `x_1` of `x`, and `x_1` is not 0. This contradicts (B). A quaternionic Heisenberg group is a Carnot group, so it is its own asymptotic cone. So it satisfies the assumption of Xie's Question 4.2.

With `N` one of these groups, `v` in `V_1` and `f = F` from part 1, `|F(n)_1 - F(1)_1| = (log(2+|n|) - log 2) |v|` for `n` in `[N,N]`. So the logarithm in 4 cannot be replaced by a slower function.
