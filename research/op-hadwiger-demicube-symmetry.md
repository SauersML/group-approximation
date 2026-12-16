---
rg: 2
id: op-hadwiger-demicube-symmetry
kind: claim
title: A convex body in R^d (d at least 5) invariant under coordinate permutations and even sign changes is a cube or is illuminated by 2^d - 1 directions
---
**Statement.** Let `d >= 5` and let `W` be the group of linear maps of `R^d` that permute the coordinates and change an even number of signs (the reflection group of type `D_d`). Let `K` be a convex body in `R^d` with `wK = K` for all `w in W`. Then `K = [-r,r]^d` for some `r > 0`, or `I(K) <= 2^d - 1`.

Here `I(K)` is the illumination number, equal to the least number of smaller positive homothets covering `K` ([[op-illumination-equals-covering]]).

The class contains the demicube, and all 1-symmetric bodies (invariant under all coordinate permutations and all sign changes). For the 1-symmetric ones, sharper bounds are known: Sun–Vritsiou, https://arxiv.org/abs/2407.10314 (`2^d - 2`), and Rotem–Schejter–Slomka, https://arxiv.org/abs/2612.09059 (`3·2^{d-2}+1`, `d >= 4`). For the larger class no earlier result was found (checked 2026-12-15).
