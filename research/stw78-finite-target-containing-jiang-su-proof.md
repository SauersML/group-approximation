---
rg: 2
id: stw78-finite-target-containing-jiang-su-proof
kind: route
title: Embed the Jiang-Su algebra in the first finite corner of An, Gong and Liu
target: stw78-finite-target-containing-jiang-su
requires:
  - stw99-lxxviii-finite-target-obstruction
---

**The algebra.** An, Gong and Liu, arXiv:2612.22470, second main theorem, construct a
simple separable unital C\*-algebra `B_0` of real rank zero with properly
infinite unit and a nonzero finite projection. Their corollary on finite corners
(Section 6, label `corners` in the source, case `n=1`) gives a
projection `p_1` in `B_0` such that `D=p_1 B_0 p_1` is simple, unital, finite and
of real rank zero, while `M_2(D)` is properly infinite.

**No quasitrace.** A normalized 2-quasitrace of `D` would extend to `M_2(D)`
with value 2 at the unit. A properly infinite unit contains two orthogonal
copies of itself, so `2 * 2 <= 2`, which is false.

**The embedding.** `D` is simple and infinite-dimensional (a finite-dimensional
`D` would have a trace), so it has no nonzero finite-dimensional
representation. Elliott and Rordam, arXiv:math/0502239, call a unital algebra an
*initial object* if it embeds unitally in every unital C\*-algebra of real rank
zero without nonzero finite-dimensional representations (Definition 2.1), and
prove that the Jiang--Su algebra is one (the corollary closing the first part
of Section 3, item (ii)). So there is a unital embedding `psi:Z -> D`.

**The map is not `O_infinity`-stable.** Apply
`stw99-lxxviii-finite-target-obstruction` to `psi`. This is the argument of Gabe
printed after Problem LXXVIII in arXiv:2506.10902, with the Jiang--Su algebra in
place of a simple AF algebra.

**The finite elements.** Let `B=M_2(D)`, `phi(z)=1_2 tensor psi(z)`, and let
`p=e_11 tensor 1_D`, a nonzero finite projection of the simple algebra `B`.
Choose a nonzero `z in Z_+` with `d_tau(z) < 1/2`. In `M_2(Z)` the rank of
`1_2 tensor z` is `2 d_tau(z) < 1`, the rank of `e_11 tensor 1`. By strict
comparison `1_2 tensor z` is Cuntz below `e_11 tensor 1`, and applying
`id tensor psi` gives

```text
c := phi(z)  is Cuntz below  p.
```

Suppose `c` were infinite, that is `c + d` (orthogonal sum) Cuntz below `c` for
some nonzero `d`. Repeating this, `c` plus `m` orthogonal copies of `d` is
below `c` for every `m`. As `B` is simple and `p` is a projection, `p` is
below `m` copies of `d` for some `m`. So two orthogonal copies of `p` are below
`2m` copies of `d`, hence below `c`, hence below `p`. Then `p` is properly
infinite, which contradicts its finiteness. So `phi(z)` is finite, and it is
not zero because `psi` is injective. QED
