---
rg: 2
id: unrestricted-wreath-of-sofic-groups-nonsofic-part-proof
kind: route
title: "Functions constant on cosets give the coset wreath product of Kun and Thom inside the full wreath product"
target: unrestricted-wreath-of-sofic-groups-nonsofic-part
requires: [kun-thom-nonsofic-wreath]
---

*Steps 1, 2, 4 and 5 of `unrestricted-wreath-of-sofic-groups-can-be-nonsofic-proof`, for soficity only.*

**Item 1.** Let `a in A` have order `2`. For a coset `g Gamma` let `a_(g Gamma) : G -> A` take the value `a` on `g Gamma` and `1` elsewhere. For `h in G`, `(h.a_(g Gamma))(x) = a_(g Gamma)(h^(-1) x)` is `a` exactly if `x in h g Gamma`. So `h.a_(g Gamma) = a_(h g Gamma)`. These functions have order `2`, and for different cosets they have
disjoint supports, so they commute and generate a copy of `(+)_(G/Gamma) Z/2` in `A^G`. It is invariant under `G`. Together with `G` it generates a copy of `(Z/2) wr_(G/Gamma) G`, which is not sofic by Theorem A of Kun and Thom. Here a group of any size is called sofic if it satisfies the usual condition for each finite subset; this passes to subgroups.

**Subgroups in both places.** Let `A_0 <= A` and `B_0 <= B`. Choose `T` in `B` such that every `b in B` is `b_0 t` for unique `b_0 in B_0`, `t in T`. For `f : B_0 -> A_0` let `F(b_0 t) = f(b_0)`. Then `(f, b) -> (F, b)` is an injective homomorphism `A_0 wr wr B_0 -> A wr wr B`: it is multiplicative in `f`, and
`F(b_1^(-1) b_0 t) = f(b_1^(-1) b_0)` for `b_1 in B_0`.

**Item 2.** `H` is a direct sum of residually finite groups, so it is residually finite, hence sofic. `L` is an extension of the sofic group `(+)_Z G` by the amenable group `Z`, so it is sofic (Elek and Szabo). `H` contains `G` as a summand and `L` contains `G` as a lamp group, so `H wr wr L` contains `G wr wr G`. `G` contains `EL_r(F_q)`
with `r >= 3`, which has even order, so it has an element of order `2`. By item 1, `G wr wr G` is not sofic. QED
