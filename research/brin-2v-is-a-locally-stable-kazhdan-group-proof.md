---
rg: 2
id: brin-2v-is-a-locally-stable-kazhdan-group-proof
kind: route
title: "An almost homomorphism gives a homomorphism to a tracial ultraproduct, and those are trivial"
target: brin-2v-is-a-locally-stable-kazhdan-group
requires: [brin-2v-is-fp-simple-with-trivial-tracial-models, brin-2v-has-kazhdan-t]
---

`2V` is infinite, finitely presented and simple by `brin-2v-is-fp-simple-with-trivial-tracial-models`, and has property (T) by `brin-2v-has-kazhdan-t`.

**Item 2.** Let `||x||_2^2 = tr(x* x)` with the normalized trace, and let `phi_n : 2V -> U(k_n)` satisfy `||phi_n(gh) - phi_n(g) phi_n(h)||_2 -> 0` for all `g, h`. Suppose that `||phi_n(g_0) - 1||_2` does not tend to `0` for some `g_0`. Pass to a subsequence on which it is at least `c > 0`, and let `w` be a nonprincipal ultrafilter on its index set.
The maps `phi_n` induce a homomorphism `phi` from `2V` to the unitary group of the tracial ultraproduct of the algebras `M_(k_n)(C)` along `w`, and `||phi(g_0) - 1||_2 >= c`. So `phi` is not trivial. This contradicts `brin-2v-is-fp-simple-with-trivial-tracial-models`.

**Item 1.** For permutations `a, b` of `k` points, with permutation matrices `P_a, P_b`, `||P_a - P_b||_2^2 = 2 d(a, b)`, where `d` is the normalized Hamming distance. So item 1 follows from item 2.

**Stability.** In both cases the trivial homomorphisms `2V -> Sym(k_n)`, `2V -> U(k_n)` are asymptotically equal to `phi_n`. A homomorphism is a partial homomorphism, so stable groups are locally stable. QED
