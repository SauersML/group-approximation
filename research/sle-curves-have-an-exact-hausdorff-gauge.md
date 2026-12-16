---
rg: 2
id: sle-curves-have-an-exact-hausdorff-gauge
kind: claim
title: "For 0 < kappa < 8, with d = 1 + kappa/8, the gauge r^d (log log(1/r))^((2-d)/2) gives almost surely every piece of a chordal SLE(kappa) curve between two positive times a positive finite Hausdorff measure (OpenAI)"
---
**ESTABLISHED (literature import)** by `sle-curves-have-an-exact-hausdorff-gauge-via-openai`. The theorem is due to
OpenAI, [*An explicit exact Hausdorff gauge for SLE*](https://github.com/openai/math/tree/main/preprints/An-explicit-exact-Hausdorff-gauge-for-SLE-September-26-2026), 26 September 2026.

That some gauge has this property is already in OpenAI, [*An exact Hausdorff gauge for SLE*](https://github.com/openai/math/tree/main/preprints/An-exact-Hausdorff-gauge-for-SLE-September-25-2026), 25 September 2026.

**In plain words.** The curves called SLE are the random curves that appear as boundaries in many models of statistical physics in the plane. They are so rough that their length is infinite, and their dimension `d` lies between one and two. With the usual `d`-dimensional measure they have size zero. Schramm asked for a correction of the power `r^d` that repairs this. One is now known: multiply `r^d` by a certain factor that tends to infinity, but extremely slowly, when `r` tends to zero. Then every piece of the curve between two positive times has a size that is neither zero nor infinite.

**Statement.** Let `0 < kappa < 8`, `d = 1 + kappa/8`, and let `h` be a continuous nondecreasing function on `[0, oo)` with `h(0) = 0` and `h(r) = r^d (log log(1/r))^((2-d)/2)` for small `r > 0`. Let `c` be a chordal SLE(kappa) curve from `0` to infinity in the upper half-plane, parametrized by half-plane capacity. Then with probability one the Hausdorff measure with gauge `h` of `c([s, t])` is positive and finite for all `0 < s < t < oo`.
The part of the whole curve in any fixed disk around `0` has finite expected measure.

With the gauge `r^d log log(1/r)`, which Schramm had suggested, almost surely no such piece has sigma-finite measure.

**History, as told in the papers.** Beffara proved that the dimension is `d`, and Rezaei that the measure with gauge `r^d` is zero. A different way to give the curves a length, the natural parametrization, is by Lawler and Sheffield, and by Lawler and Zhou for all `kappa < 8`; Lawler and Rezaei identified it, up to a constant factor, with the Minkowski content. Holden and Yuan showed that, again up to a constant factor, it is also the variation of the curve over fine partitions of the time, with the gauge `r^d (log log(1/r))^(-(d-1))`. A Hausdorff measure allows arbitrary covers instead of partitions, and its correction is a different one.

**What it gives us.** No page here depends on it yet.

**Not said.** Only chordal curves in the half-plane with fixed `kappa < 8` are treated, and the exceptional event may depend on `kappa`. The value of the measure is not compared with the natural parametrization. How this gauge is related to the one in the first paper is open.
