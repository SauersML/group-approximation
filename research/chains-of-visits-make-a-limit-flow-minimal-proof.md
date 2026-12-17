---
rg: 2
id: chains-of-visits-make-a-limit-flow-minimal-proof
kind: route
title: "A visit makes the wound-up circle of the new box run once around a circle of the old one; go down the chain, and compare the limit with one level only"
target: chains-of-visits-make-a-limit-flow-minimal
requires:
  - later-steps-cost-nothing-in-the-cores
---

Notation as in the claim. `A_n` denotes constants that do not depend on `N_n`.

## 1. A visit is a full circle

**There is `A_n` such that for all large `N_n`: if `m` visits `b`, then for every full circle `S` of `m` there is a full circle `S'` of `b` such that every point of `S'` is within `A_n / N_n` of `S`.**

*Proof.* `S = G_(n-1) g_n(c)` for a circle `c` of `m`. As `m` is subordinate, the direction of `c` inside `C^(k_n)` of `b` is a positive multiple of `d/ds + w` or of its negative, where `w` is a combination of `d/dr` and `d/df` with coefficients at most `M_n`. So on the arc of the visit `r` and `f` change at most `M_n` times as fast as `s`. In the core `g_n` sends `(r, f, s)` to `(r, f + 2 pi N_n c_0 s + const, s)`, where `c_0 > 0` is the slope of the device. So the angle of `g_n(c)` changes by at least `2 pi N_n c_0 - M_n` for each unit of `s`. For large `N_n` it goes once around while `s` changes by at most `2/(N_n c_0)`, which is less than `sigma_n`. Meanwhile `r` changes by at most `2 M_n/(N_n c_0)`. So this piece of `g_n(c)` passes every point of a circle of `b` at a distance of at most a constant divided by `N_n`. Now apply `G_(n-1)`, whose Lipschitz constant does not depend on `N_n`. QED

## 2. The theorem

*The times.* By (V1) and Lemma 2 of `later-steps-cost-nothing-in-the-cores` there is a time `T_n >= 1`, not depending on `N_n`, such that every orbit piece of `X_n` of length `T_n` contains a full turn of a box of `P_n`: the image under `G_(n-1)` of a curve in the turning part on which `r` is constant and `f` goes once around. (For `n = 1` the proof is the same.) Near the two ends of the turning part the device does not turn; elsewhere the height gained during one turn tends to 0 as `N_n` grows. A piece that is longer by a bounded amount also contains a turn of the second kind. So we may assume that the turn is within `2^-n` of a full circle, if `N_n` is large.

*The choice of `N_n` and `h_n`.* Take `N_n` so large, and then `h_n` so small, that

1. the flows of `X_n` and `X_(n+1)` differ by at most `2^-n` for all `|t| <= T_1 + ... + T_n` (Lemma 1 there; `T_1, ..., T_n` are known before `N_n`);
2. the unit fields `X_n` and `X_(n+1)` differ by at most `2^-n` everywhere (the remark at the end of the proof there);
3. `A_n / N_n <= 2^-n`, and the turns above are within `2^-n` of full circles.

Then the fields converge uniformly, the flows converge uniformly on bounded times, and the limit is a flow with a continuous generating field.

*All orbits are dense.* Take `n` and `m` as in (V3), an orbit piece of the limit of length `T_m`, and a point `p`. The orbit piece of `X_m` with the same start stays within `2^(1-m)` of it. It contains a full turn of a box `b_m` of `P_m`, so it comes within `2^-m` of every point of a full circle `S_m` of `b_m`. By (V2) there is a box `b_n` of `P_n` all of whose full circles come within `e_n` of `p`. Take the chain from `b_m` to `b_n`. By section 1 there are full circles `S_(m-1), ..., S_n` of its boxes such that every point of `S_j` is within `2^-j` of `S_(j+1)`. So every point of `S_n` is within `2^(1-n)` of `S_m`. Together the orbit piece of the limit comes within

    e_n + 2^(1-n) + 2^(2-m)

of `p`. This holds for every start and every `p`, and it tends to 0 along the `n` of (V3). QED

## 3. The hub

Let `b_1, ..., b_B` be the boxes of `P_n`. Since every box is visited by some box of the next level, there is for each `j` a box of `P_(n+j-1)` from which `b_j` can be reached by a chain; for `j = 1` it is `b_1` itself. Let the hub of `P_(n+j)` visit the hub of `P_(n+j-1)` and this box. Then the hub of `P_(n+B)` reaches all of `P_n`, and every box of `P_(n+B+1)` visits this hub. So (V3) holds for `n` with `m = n+B+1`. Start again with `m` in place of `n`. QED

## 4. Partners

Fix a target `t` in `P_n`. For a box `X` of a level `j > n` let `d(X)` be the smallest distance, in the graph of (ii) on `P_n`, from `t` to a box of `P_n` that `X` reaches by a chain. It is finite by (i) and (ii).

**For every `Y` in `P_j`, `j > n`, with `d(Y) > 0` there is `Y'` in `P_j` that visits a common box with `Y` and has `d(Y') < d(Y)`.** *Proof by induction on `j`.*

- `j = n+1`: let `b` be a box visited by `Y` that is nearest to `t`. By (ii) some box `Y'` of `P_(n+1)` visits both `b` and the next box on a shortest way from `b` to `t`.
- From `j` to `j+1`: `Y` visits some `Z` in `P_j` with `d(Z) = d(Y)`. There is `Z'` in `P_j` that visits a common box with `Z` and has `d(Z') < d(Z)`. By (iv) some `Y'` in `P_(j+1)` visits both `Z` and `Z'`. So `Z` is visited by `Y` and by `Y'`, and `d(Y') <= d(Z') < d(Y)`.

Choose `p(Y) = Y'` for these `Y`. Every box `X` of the next level visits some `Y`, and by (iii) also `p(Y)`. So `d(X) < d(Y)` if `d(Y) > 0`, and `d(X) = 0` otherwise. The largest value of `d` therefore falls from level to level until it is 0. Then every box reaches `t`, and by (i) this stays true at all later levels.

Now take the boxes of `P_n` as targets one after the other. For a later target, start at the level already reached, and take as target there a box that reaches it; there is one by (i). After finitely many levels every box reaches every box of `P_n`. So (V3) holds for this `n`. Start again from there. QED

## 5. Nets

`G_(n-1)` is fixed, so it is enough to find the points for `g_n`. Outside the boxes `g_n` is the identity. In a box take all points `(r, f, s)` with `r`, `f` and `s` in fine finite nets. At a fixed height `s` the device acts as `p_s R`. Here `R` turns each circle `r = const` by an angle that depends on `r`, `s` and `N_n`, and `p_s` is the isotopy that moves the support of `v`; during the turning `p_s` is the identity, and after the turning back `R` is. A turned net on a circle is a net of the circle, so the image under `R` is again a net of the disc, equally fine. `p_s` has a Lipschitz constant that does not depend on `N_n`: the disc that is shrunk is scaled down, and the ring around it is stretched by a bounded factor. During the turning back the points in the small disc are within `2/N_n` of each other, and nothing changes outside. So the image is a net of the disc in each case, coarser at most by a bounded factor. QED
