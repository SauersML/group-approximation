---
rg: 2
id: op-squarepeg-small-fingers
kind: claim
title: Near a self-similar point without squares, fingers of a fixed relative size leave a square, whatever the rest of the curve
---
**True but nearly trivial**, see the second paragraph. **Rests on** the theorem of Asano and Ike that every Jordan curve of finite length contains a square (`op-squarepeg-liouville-regular`, a preprint). A second preprint, by O. Paloviita, is only quoted in the remarks; no proof here uses it.

**How much this says (corrected 2026-12-16).** Less than we first thought. `J_0` itself contains a square. If none of its corners is one of the points `c_m` below, this square stays on the curve as soon as the fingers are small enough, for a trivial reason, however they wind. So item 1 has content only if every square of `J_0` has a corner at some `c_m`. What is left is in item 2: the size of the fingers, relative to their distance from `x`, can be fixed without knowing the rest of the curve.

**Setting.** `J_0: R/Z -> C` is a Jordan curve of finite length, `x = J_0(t_*)` one of its points, and `rho > 0` is such that

(N) no square has all four corners on `J_0` and in the closed disc `B(x, rho)`.

`c_1, c_2, ...` are distinct points of `J_0`, different from `x`, in the open disc of radius `rho` about `x`, with `c_m -> x`. For radii `r_m > 0` let `D_m = B(c_m, r_m)` (closed discs). A Jordan curve `J: R/Z -> C` *arises from `J_0` by fingers in the discs `D_m`* if there are disjoint closed intervals `T_m`, not containing `t_*`, with

- `J = J_0` outside the union of the `T_m`, and `J(T_m)` and `J_0(T_m)` are contained in `D_m`;
- `J` has finite length on each `T_m`.

Inside `D_m` the curve `J` is arbitrary apart from the finite length: it may run round a centre any number `N_m` of times and back again, for instance. The length of `J` near `x` may be infinite, and the areas swept on the way in and out of the fingers need not tend to `0`.

**Statement.**

1. There are radii `r_m > 0`, depending only on `J_0`, `x`, `rho` and the points `c_m`, such that every Jordan curve that arises from `J_0` by fingers in the discs `D_m` contains the four corners of a square.
2. Suppose that `x = 0` and that inside `|z| <= rho` the curve `J_0` coincides with a closed set `G` with `mu G = G` for some `mu` in `C`, `|mu| > 1`, and that `G` contains no square at all. Let `c_m = mu^(-m) c` with `c` in `G`, `0 < |c| < rho`. Then in item 1 one can take `r_m = kappa |c_m|` with a constant `kappa > 0` that depends only on `G`, `mu` and `c`, not on `rho` or on `J_0` outside the disc.
3. *(The spiral that swallows an odd number of squares, with fingers.)* Let `J_0` consist of the part of the spiral `G` of `op-squarepeg-odd-spiral-has-no-square` in `|z| <= 1` and a polygon in `|z| >= 1`. Let `c` be an inner point of an edge of `G`, `|c| < 1`. There is `kappa > 0`, depending only on `c`, such that every curve that arises from `J_0` by fingers in the discs of radius `kappa |c_m|` about the points `c_m = mu^(-m) c`
   contains a square, whatever the numbers `N_m` of turns are. Suppose moreover that there are `eta > 0`, independent of `m`, and `s_m < t_m` inside each `T_m` with two properties: (a) near `[s_m, t_m]` the curve `J` is a `C^1` embedding with non-zero derivative; (b) from `s_m` to `t_m` it stays outside the disc of radius `eta |c_m|` about `c_m`, and its angle about `c_m` changes monotonically by at least `2 pi |mu|^(2m)`. Then `J` is not Liouville regular.

**Meaning.** For the curves in item 3 with fingers as in its last sentence, the count of cyclic squares mod 2 gives no square already for `J_0` (`op-squarepeg-spiral-loses-odd-count`), and the swept areas do not converge, so the theorem of Asano and Ike does not apply to `J`. They still have a square; the proof needs the fingers to be small. A counterexample with one bad point needs changes near the point that hit every square of the curve built so far. For fingers of relative size at most `kappa` item 2 shows that even this is not enough; nothing here bears on larger changes. O. Paloviita (*A non-regular arc with no inscribed square*, https://doi.org/10.5281/zenodo.24785004, 3 December 2026, computer-assisted, not refereed) constructs an arc with infinitely many fingers, whose turns approach limit circles very fast, that has no square near its bad point.

**Relation to the literature (2026-12-16).** Paloviita (same paper, Remark 22) treats a closed curve that carries fingers on one arm and leaves `x` along the same line, by the same idea of cutting the curve near `x`; he asks (Section 6, question 3) whether every Jordan curve through such a point has a square. For two arms with different tangent rays and fingers small compared with their distance from `x` see
`op-squarepeg-cone-cut-points`. We did not find the statement above in a search of the literature.

**Not covered.** Points `x` with squares of `J_0` in every neighbourhood: fingers may destroy those, and (N) excludes this case. Fingers that are not small compared with their distance from `x` (in item 2: ratio above `kappa`); in particular arms that wind round `x` itself and turn back infinitely often. (Arms that wind round `x` without turning back near `x` are treated in `op-squarepeg-winding-arms`.)
