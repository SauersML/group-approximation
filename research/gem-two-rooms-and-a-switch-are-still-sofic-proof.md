---
rg: 2
id: gem-two-rooms-and-a-switch-are-still-sofic-proof
kind: route
title: A finite-index subgroup of Grigorchuk's group contains two commuting copies of itself, and everything glued from it along amenable subgroups is sofic
target: gem-two-rooms-and-a-switch-are-still-sofic
requires: []
---

The notation and the four points are those of `gem-two-rooms-and-a-switch-are-still-sofic`. Taken from the literature: Grigorchuk's group is amenable, the subgroup `L` below has finite index and contains `L x L`, and HNN extensions of sofic groups over amenable subgroups are sofic.

## Proof

**The programs.** Let `Gamma = <a, b, c', d>` be Grigorchuk's group acting on the binary tree: `a` exchanges the two halves, `b = (a, c')`, `c' = (a, d)`, `d = (1, b)`. Let `L` be the normal
closure of `(ab)^2`. Standard facts: `L` has finite index in `Gamma`, so it is finitely generated; it contains `L x L`, one factor on each half of the tree; `Gamma` is amenable
and not virtually abelian. So `L` is amenable and not abelian.

**The two rooms.** Applying `L x L <= L` twice, `L` contains a copy of itself on the subtree below each of the four vertices `00, 01, 10, 11`. Let `phi : L -> L` send `x` to its copy below `11`. This is an injective
homomorphism. Let `t = (ab)^2 = (c'a, ac')`. Since `c'` fixes the first level and `a` exchanges it, `t` exchanges `10` and `11`. So `t phi(L) t^(-1)` lies in `L` and acts only below `10`. It commutes with `phi(L)`.

**The group.** Let `H = < L, u | u x u^(-1) = phi(x) for x in L >`. This ascending HNN extension is a union of conjugates of `L`, extended by `Z`. So `H` is amenable. Let `G = < H, c | c commutes with L >`.

- *1* holds with `V = phi(L)`.
- *2.* `t` is not in `V`, since `V` moves nothing outside the subtree below `11`. In the HNN extension `G` of `H`, the element `c` commutes with exactly the elements of `L` among those of `H`. Now `u c u^(-1)` commutes with `t` only if `c`
  commutes with `u^(-1) t u`, that is, only if `u^(-1) t u` is in `L`, that is, `t in V`.
- *3.* In a finite quotient the images of `L` and of its conjugate `V <= L` have equally many elements, so they are equal. The same holds for `t V t^(-1)`. These two commute, so the image of `L` commutes with itself. The image of `u c u^(-1)`
  commutes with that of `V`, which contains that of `t`.
- *4.* `H` is amenable, so sofic. `G` is an HNN extension of a sofic group over the amenable subgroup `L`, so it is sofic (Collins--Dykema, Elek--Szabo, Paunescu). QED
