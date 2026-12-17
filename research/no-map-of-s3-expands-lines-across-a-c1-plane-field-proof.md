---
rg: 2
id: no-map-of-s3-expands-lines-across-a-c1-plane-field-proof
kind: route
title: "Stretching makes the plane field integrable; a Reeb component gives closed orbits of bounded length for smooth fields nearby; their limit can be shrunk by the inverse map"
target: no-map-of-s3-expands-lines-across-a-c1-plane-field
requires: []
---

Suppose that there is such a map `h`.

## 1. The plane field is integrable

`S^3` is simply connected, so `E^cs = ker a` for a `C^1` form `a` without zeros, and `h^*a = f a` with a function `f`. For a unit vector `e` in `E^u` the number `|a(e)|` lies between two positive constants, and `f = a(Dh e)/a(e)`. So for a high power of `h` we have `|f| > 1` everywhere. Replace `h` by an even power, so that `f > 1` and `h` preserves the orientation. Since `h` is `C^2`, the form `h^*a` and the function `f` are `C^1`, and

    h^*(a ^ da) = f a ^ (df ^ a + f da) = f^2 a ^ da.

Write `a ^ da = K vol`, and let `K_+` be the positive part of `K`. Then `h^*(K_+ vol) = f^2 K_+ vol`, and integration gives `int K_+ vol = int f^2 K_+ vol`. So `K_+ = 0`. In the same way the negative part is 0. So `a ^ da = 0`, and `E^cs` is tangent to a foliation of class `C^1`.

## 2. Smooth fields near E^u have closed orbits of bounded length

By the theorem of Novikov and Solodov the foliation has a Reeb component `R`, with boundary torus `T`. Let `X_0` be the continuous unit field along `E^u` that points into `R` along `T`. Let `r` be a function of class `C^2` on `R` near `T` (the torus `T` is only `C^2`) with `r = 0` on `T` and `dr(X_0) > 0` for `r <= s_0`; continue it so that `r > s_0` on the rest of `R`. Let `X` be a smooth field close to `X_0`.

The interior of `R` is fibred over the circle by the leaves, which are planes, and the projection to the circle is of class `C^1`. Let `L` be one of them. `X` crosses all leaves in one direction. For `0 < s' <= s_0` the set `{r >= s'}` is compact and lies in the interior, forward orbits do not leave it, and on it the speed at which `X` crosses the leaves lies between two positive constants. These are the same for all `X` close to `X_0`. So the return map `P` of `L` is defined, and on `{r >= s'}` the return times lie between two positive constants.

Fix `s < s_0`. The part of `L` in `{r >= s}` is compact. Let `D` be a closed disc in `L` that contains it, and `s'` so small that `D` lies in `{r >= s'}`. As `dr(X)` is bounded below near `T`, every orbit that starts in `D` is in `{r >= s}` after a bounded time and stays there. So there is a number `N`, the same for all `X` close to `X_0`, such that `P^N` maps `D` into `D`. By Brouwer's theorem `X` has a closed orbit, and its length is at most a constant that does not depend on `X`.

## 3. A closed curve along E^u, and the end

*There are no very short closed curves along `E^u`.* In a small ball some linear function in a chart grows along `X_0`, and also along every field close enough to `X_0`.

Let smooth fields `X_n` converge uniformly to `X_0`. Their closed orbits from Section 2 have bounded length and are not arbitrarily short. By the theorem of Arzela and Ascoli a subsequence converges to a closed `C^1` curve `c` along `E^u`. The closed curves `h^(-m)(c)` also run along `E^u`, and their lengths tend to 0, because `h` expands `E^u` uniformly. This contradicts the first remark of this section. QED
