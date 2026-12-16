---
rg: 2
id: shifts-with-moving-alphabet-have-poulsen-measures-pf
kind: route
title: "Make a measure independent over the classes of a finite subrelation: it stays invariant, it becomes ergodic, and it is close to the old measure"
target: shifts-with-moving-alphabet-have-poulsen-measures
requires: []
---

**Step 0. Finite pieces of orbits.** The action on `W` is free and `G` is amenable. By Ornstein and Weiss there are an invariant Borel set `W_0` with
`m(W_0) = 1` and Borel equivalence relations `R_1 ⊂ R_2 ⊂ ...` on `W_0` with finite classes, whose union is the orbit relation. For `w` in `W_0` let
`P_n(w)` be the partition of `G` in which `g` and `g'` lie in one class if and only if `gw` and `g'w` are `R_n`-equivalent. All classes are finite,
because the action is free. Moreover `g` and `g'` lie in one class of `P_n(hw)` if and only if `gh` and `g'h` lie in one class of `P_n(w)`. (*)

**Step 1. Independent pieces.** Let `ν` be in `M_m`. Disintegrate it over `W`: `ν = ∫ δ_w × ν_w dm(w)` with probability measures `ν_w` on `K^G`. Write `hy` for
`(y_gh)_g`. As `ν` is invariant, `ν_hw = h_* ν_w` for all `h` and almost all `w`; make `W_0` smaller so that this holds on `W_0`. For a subset `C` of `G`
let `ν_w^C` be the image of `ν_w` in `K^C`. Put

    ν_n,w = product of the measures ν_w^C over all classes C of P_n(w),     ν_n = ∫ δ_w × ν_n,w dm(w).

By (*) and `ν_hw = h_* ν_w` we have `ν_n,hw = h_* ν_n,w`, so `ν_n` is invariant. For each `g` the letter `y_g` has the same law under `ν_n,w` as under `ν_w`, so
it lies in `D(gw)` almost surely. So `ν_n` lives on `X_D` and belongs to `M_m`.

**Step 2. They are close to `ν`.** Let `F` be a finite subset of `G`, and let `f` be a continuous function on `W × K^F`. Let `E_n` be the set of all `w` in
`W_0` such that `F` lies in one class of `P_n(w)`. The sets `E_n` grow, and their union is `W_0`, because the union of the `R_n` is the orbit relation. For
`w` in `E_n` the measures `ν_n,w` and `ν_w` have the same image in `K^F`. So the integrals of `f` for `ν_n` and `ν` differ by at most
`2 ‖f‖ (1 - m(E_n))`, and this tends to zero. Such functions `f` are dense in `C(W × K^G)`. So `ν_n → ν`.

**Step 3. They are ergodic.** Let `s: W_0 → W_0` be a Borel map that is constant on each class of `R_n` and takes its value in the class. For `v` in the image of `s`
let `C_v` be the class of `1` in `P_n(v)`, a finite subset of `G`. Choose a Borel map that sends `v` and a number `u` in `[0,1]` to a point `Φ(v,u)` of `K^(C_v)`, such that
the image of Lebesgue measure `λ` under `Φ(v, ·)` is `ν_v^(C_v)`. This is possible, since `K` is a standard Borel space and `C_v` takes countably many values.

Let `G` act on `[0,1]^G` by the same formula, `(hu)_g = u_gh`. For `w` in `W_0` and `g` in `G` let `t` be the element with `tw = s(gw)`, and put

    y_g = the letter of Φ(tw, u_t) at the place g t^-1.

Here `g t^-1` lies in `C_tw`, because it moves `tw` to `gw`. Let `π(w,u) = (w,y)`.

*The map `π` commutes with `G`.* Replace `(w,u)` by `(hw, hu)`. The element that belongs to `hw` and `g` is `t' = t h^-1`, where `t` belongs to `w` and `gh`. Then
`t'hw = tw`, `(hu)_t' = u_t` and `g t'^-1 = gh t^-1`. So the new letter at `g` is the old letter at `gh`.

*The image of `m × λ^G` is `ν_n`.* Fix `w`. A class `C` of `P_n(w)` belongs to one `t`, the element of `C` with `tw = s(gw)` for all `g` in `C`, and `C = C_tw t`.
Different classes have different `t`, so their letters are independent. The law of `(y_g)` with `g` in `C` is the image of `ν_tw^(C_tw)` under
`g t^-1 ↦ g`, and by `ν_tw = t_* ν_w` this is `ν_w^C`.

So the system `(X_D, ν_n)` is a factor of the product of `(W, m)` with the Bernoulli shift `([0,1]^G, λ^G)`. As `G` is infinite, the Bernoulli shift is mixing, and its product
with an ergodic system is ergodic. So `ν_n` is ergodic. This proves part 1.

**Step 4. One point or Poulsen.** If `D(w)` is a single point `c(w)` for almost every `w`, then `y_g = c(gw)` almost surely for all `g`, so `M_m` has only one element. (It is not empty, see below.)

Otherwise let `f_1, f_2, ...` be dense in `C(K)`. For each `w` for which `D(w)` has two points, some `f_j` is not constant on `D(w)`. So there is one `f = f_j` such that
`max f|D(w) > min f|D(w)` on a set of positive measure. As `D` is closed, the maximum is an upper semicontinuous function of `w` and the minimum is a lower semicontinuous one. By
the selection theorem of Kuratowski and Ryll-Nardzewski there are Borel maps `p, q: W → K` such that `p(w)` and `q(w)` are points of `D(w)` at which `f` takes its
maximum and its minimum on `D(w)`. The images of `m` under `w ↦ (w, (p(gw))_g)` and `w ↦ (w, (q(gw))_g)` are in `M_m`. The integral of `f(y_1)` is larger for the first one. So
`M_m` has more than one point. (The same construction shows that `M_m` is never empty.)

The invariant probability measures of `X_D` form a metrizable Choquet simplex, whose extreme points are the ergodic measures. `M_m` is closed, and it is a face: if a
proper convex combination of two invariant measures projects to `m`, then both project to `m`, because `m` is ergodic. So `M_m` is a Choquet simplex, and its extreme
points are its ergodic measures. They are dense by part 1. By Lindenstrauss, Olsen and Sternfeld (1978) there is only one such simplex with more than one point. This
proves part 2.

**Step 5. Factors.** Let `m` be the only invariant measure of `W`. Then it is ergodic, and `M_m` is the set of all invariant measures of `X_D`. Let `X_D → Z` be a continuous
map onto a compact metrizable `G`-space that commutes with `G`. Every invariant measure of `Z` is the image of one of `X_D`, because `G` is amenable. The image of an ergodic
measure is ergodic. So the ergodic measures are dense for `Z` too, and part 3 follows as before.

**Step 6. Nested blocks.** Let `W` be the inverse limit of the groups `Z/l_n`, on which `1` acts by adding one. The action is free, as `l_n → ∞`, and Haar measure `m` is
the only invariant probability measure. For `w = (w_n)` let `D(w)` be the intersection of the sets `D_n,w_n`. They are nested, closed and not empty, so `D(w)` is not
empty. The set `D` is closed, because the condition at level `n` depends only on `w_n`.

The projection `(w,y) ↦ y` maps `X_D` onto `X`. It maps into `X`: use the phase `w_n` at level `n`. It is onto: for `x` in `X` let `Q_n` be the set of all phases `p` in `Z/l_n` that are good for `x` at
level `n`. It is finite and not empty, and reduction maps `Q_n+1` into `Q_n`. So there is a point `w` in the inverse limit of the sets `Q_n`, and `(w,x)` lies in `X_D`. By part 3
the invariant measures of `X` form a single point or the Poulsen simplex.

If `D(w)` is a single point almost everywhere, `X_D` has only one invariant measure, so `X` has only one. Otherwise the two measures in Step 4 have different integrals for a
function of the letter `y_1` alone, that is of the letter at time zero. So their images in `X` are different, and `X` has the Poulsen simplex.

It remains to translate the condition. The diameter of `D(w)` is the limit of the decreasing numbers `diam D_n,w_n`, by compactness. So the measure of `{w : diam D(w) ≥ ε}` is the
limit of the shares of those `j` in `Z/l_n` with `diam D_n,j ≥ ε`. The set of all `w` for which `D(w)` has more than one point has positive measure if and only if one of these
limits is positive. ∎
