---
rg: 2
id: amenable-by-free-product-heard-by-permutations-proof
kind: route
title: "The same proof as for PSL_2(Z), with uniformly random free actions of the finite factors as good sets"
target: amenable-by-free-product-heard-by-permutations
requires: [free-actions-of-free-products-strongly-converge, free-times-finite-has-strong-permutation-models, amenable-by-modular-has-strong-permutation-models]
---

1. **Without copies of `Z`.** Leave out trivial factors. Let `L'` be the free product in which each copy of `Z` in `L` is replaced by `Z/2 * Z/2`. As `Z` is a subgroup of `Z/2 * Z/2`, `L` is a subgroup of `L'`. `L'` is a free product of finite groups. It is not amenable, since `L` is not, so it has at least two factors and is not `Z/2 * Z/2`.
2. **Good sets.** By `free-actions-of-free-products-strongly-converge` there are finite sets `Y_n` (chosen as in step 1 of the proof for `PSL_2(Z)`) with actions of `L'` in which the finite factors act freely, such that for each `z` in `C[L']` the norm on the functions with sum 0 tends to the norm on `l^2(L')`. Let only `L` act. For `z` in `C[L]` the norms on `l^2(L)` and `l^2(L')` are equal.
3. **Stabilizers.** `L` is finitely generated and not amenable. By Kesten's theorem it has one orbit on `Y_n` for large `n`. So `Y_n = L/H_n`. By Kurosh's theorem `H_n` is a free product of a free group and of subgroups of conjugates of the finite factors of `L`. The factors act freely, so these subgroups are trivial, and `H_n` is free. It has finite index in `L`, so its rank is finite and at least 2.
4. **The end.** Now steps 3 to 5 of the proof of `amenable-by-modular-has-strong-permutation-models` apply word for word, with `L` in the place of `M`: the preimage of `H_n` in `G` is a semidirect product of `N` with `H_n`, it is heard by part 2 of `free-times-finite-has-strong-permutation-models`, and the lemma on that page builds the sets for `G`. For `A wr L` the preimage of `H_n` is `A^m wr H_n`, where `m` is the index, and one uses part 3. QED
