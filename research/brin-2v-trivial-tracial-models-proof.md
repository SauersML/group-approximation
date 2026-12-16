---
rg: 2
id: brin-2v-trivial-tracial-models-proof
kind: route
title: "Lift a homomorphism to unitary matrices and apply the linear collapse inequality"
target: brin-2v-is-fp-simple-with-trivial-tracial-models
requires: [brin-2v-tracial-collapse, brin-groups-nv-are-fp-and-simple]
---

Item 1 is `brin-groups-nv-are-fp-and-simple`.

Item 2. Fix a finite presentation with generators `S` and relators `Q`. By `brin-2v-tracial-collapse` there is a constant `C` such that for every `d` and all unitary matrices `U_s in M_d(C)`, `s in S`,

    max_s ||U_s - 1||_2 <= C max_(w in Q) ||w(U) - 1||_2,      ||A||_2^2 = Tr(A*A)/d.

Let `f` be a homomorphism from `2V` to the unitary group of a tracial matrix ultraproduct. Every unitary of the ultraproduct is represented by a sequence of unitary matrices. Choose such sequences for the `f(s)`. Each of the finitely many relators tends to `1` in `||.||_2` along the ultrafilter. So does each generator, by
the inequality. So `f = 1`. `2V` is not trivial, so it has no injective homomorphism to such a group, and it is not hyperlinear. QED
