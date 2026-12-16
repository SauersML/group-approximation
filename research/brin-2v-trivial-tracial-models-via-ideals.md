---
rg: 2
id: brin-2v-trivial-tracial-models-via-ideals
kind: route
title: "A tracial ultraproduct is a quotient of a bounded matrix product by a proper star ideal"
target: brin-2v-is-fp-simple-with-trivial-tracial-models
requires: [brin-2v-trivial-maps-to-matrix-ideal-quotients, brin-groups-nv-are-fp-and-simple]
---

Item 1 is `brin-groups-nv-are-fp-and-simple`.

Item 2. Let `M` be the tracial ultraproduct of matrix algebras `M_(d_i)(C)`, `i in I`, along an ultrafilter `U`. By definition `M = A/J`, where `A` is the algebra of bounded families `(x_i)` and `J` is the set of those with `lim_U ||x_i||_2 = 0`, `||x||_2^2 = Tr(x*x)/d_i`. `J` is a two-sided `*`-ideal, because
`||x y||_2 <= ||x|| ||y||_2`, `||y x||_2 <= ||x|| ||y||_2` and `||x*||_2 = ||x||_2`. It is proper, because `||1||_2 = 1`. By `brin-2v-trivial-maps-to-matrix-ideal-quotients` every homomorphism `2V -> U(A/J)` is trivial. `2V` is not trivial, so it is not hyperlinear. QED

This does not use `brin-2v-tracial-collapse`.
