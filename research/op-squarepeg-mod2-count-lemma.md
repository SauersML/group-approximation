---
rg: 2
id: op-squarepeg-mod2-count-lemma
kind: claim
title: The mod 2 number of cyclic inscribed squares above a given size is stable under uniform convergence and is one for locally monotone curves
---
**Setting.** `T = R/Z`. A *Jordan curve* is a continuous injective map `c: T -> R^2 = C`. It is *locally monotone*
at `t` if there are an open arc `I` containing `t` and a vector `v` with `s -> c(s).v` strictly monotone on `I`
(Stromquist). A *cyclic square* of `c` is a set of four distinct parameters which, taken in their cyclic order
`t0, t1, t2, t3` on `T`, give the corners `c(t0), c(t1), c(t2), c(t3)` of a square in their order round the square
(either sense). Its size is the diameter of the four corners.

For `t` in `T^4` with `z_i = c(t_i)`, `d0 = z0 - z2`, `d1 = z1 - z3`, put

`F_c(t) = ( z0 - z1 + z2 - z3 , |d0|^2 - |d1|^2 , d0.d1 )` in `C x R x R = R^4`.

`Y` is the set of quadruples of distinct points in cyclic order, `Ybar` its closure in `T^4` (weak cyclic order),
and `g(t0,t1,t2,t3) = (t1,t2,t3,t0)`; `g` generates a free action of `Z/4` on `Y`, and `F_c(g t) = -F_c(t)`.

A number `e > 0` is *admissible* for a continuous map `c: T -> C` if no zero of `F_c` in `Ybar` has
`diam{c(t_i)} = e`.

**Statement.**
1. For every continuous `c` and admissible `e` there is a well defined `I_e(c)` in `Z/2`: the number mod 2 of
   cyclic squares of size `> e`, counted with multiplicity (the mod 2 number of zeros of a generic perturbation
   of the section of the flat bundle `Y x_{Z/4} R^4` over `Y/(Z/4)` given by `F_c`, near the compact set of zeros of
   size `> e`). If `c` is `C^1` near the parameters of the squares of size `> e` and these are finite in number and
   transverse zeros, it is their number mod 2. The count is additive over disjoint open and closed parts of the
   zero set and does not change under homeomorphisms of the parameter circle.
2. If `c_n -> c` uniformly and `e` is admissible for `c`, then for all large `n` it is admissible for `c_n` and
   `I_e(c_n) = I_e(c)`.
3. If `c` is a Jordan curve that is locally monotone at every parameter, then for some `e0 > 0` it has no cyclic
   square of size `<= e0`, and `I_e(c) = 1` for `0 < e <= e0`.
4. Consequently, if a Jordan curve `J` has no cyclic square, then `I_e(J) = 0` for every `e > 0`, and every
   sequence of locally monotone Jordan curves converging uniformly to `J` has total count `1`, all of it carried
   by squares whose sizes tend to `0`.

5. (Simple inscribed polygons.) Let `w(h)` be the largest parameter distance `|s-t|` with `|J(s)-J(t)| <= h`; it tends
   to `0` with `h` for an injective `J`. Let `J` be a Jordan arc on `[a,b]`, `h > 0`, and `a = t_0 < ... < t_N = b` with
   `|J(t_k) - J(t_{k+1})| <= h` for all `k` and `N` least possible. Then the polygon `J(t_0) J(t_1) ... J(t_N)` is
   simple, and its steps `t_{k+1} - t_k` are at most `w(h)`. The same holds for closed Jordan curves and cyclic chains
   (parameters `t_1, ..., t_N` in cyclic order, once round `T`, all chords `|J(t_k) - J(t_{k+1})|`, `k` mod `N`, at most `h`),
   if `w(h) < 1/8` and the steps are required to have parameter length at most `1/8`.

Item 3 contains Stromquist's theorem (`op-squarepeg-locally-monotone`). The mod 2 count itself is classical
(Schnirelman, Stromquist, Matschke); what is used later is the form with a size cut-off, which makes sense for
every continuous curve.
