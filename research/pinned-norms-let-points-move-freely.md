---
rg: 2
id: pinned-norms-let-points-move-freely
kind: claim
title: "If a norm is pinned between two quadratic forms at each point, one can freely add an isometry that carries one given point to another, without any loss in the constants"
---

**In plain words.** Is a separable space in which every point of the unit sphere can be carried to every other one by an isometry always a Hilbert space? To build another one, one adds isometries one after the other and must keep the norm under control. Bounds on derivatives of the norm do not go well with changes of coordinates. Here the norm is held differently: at each point it lies between two Hilbert norms that touch it there. This condition means the same in all coordinates, so it goes well with every group. With it, a new isometry that carries one given point to another costs nothing.

**Setting.** Let `K >= 1`. A *system* on a real vector space `E` consists of a subset `V` of `E` without 0, closed under multiplication by numbers other than 0, and for each `y` in `V` two positive definite quadratic forms `L_y` and `U_y`, which do not change when `y` is multiplied by a number, such that

    L_y <= U_y'  for all y, y' in V,     L_y(y) = U_y(y) =: n(y)^2,     U_y <= K L_y.

Then `sup L_y` and `inf U_y` both agree with `n^2` on `V`. The square root of `sup L_y` is a norm on `E`, and all forms are comparable with the constant `K`. So the completion is isomorphic to a Hilbert space.

**Proposition.** Let a group `G` act linearly on `E` and permute the system: `L_(gy) = L_y o g^(-1)`, `U_(gy) = U_y o g^(-1)`. Let `x, x'` be in `V` with `n(x) = n(x') = 1`. Then there are a space `E_1` that contains `E`, an action of the free product `G_1 = G * <t>` with an infinite cyclic group on `E_1` that extends the action of `G`, and a system on `E_1` that `G_1` permutes, with the same `K`, which restricts to the old one on `E`, such that `t x = x'`. Its set `V_1` is the union of all `gV`.

The same holds for any set of pairs `(x, x')` at once. So after countably many steps the group carries every point of `V` with `n = 1` to every other one. This is about actual norms, not only about first order.

**What it does not give.** `V` is then only a union of subspaces and not the whole space. What is missing for a separable transitive space that is not a Hilbert space is the step (Ext): to give forms, with the same `K` or with a convergent product of constants, to the points outside `V`, compatible with the group. See Attempt 12 on `separable-transitive-banach-space-is-hilbert`.

**Status.** Proved by hand by an AI agent on 17 December 2026, read step by step by another one. No human expert has read it. No search for earlier work was made; we do not call it new.
