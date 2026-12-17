---
rg: 2
id: locally-finite-by-free-groups-are-lef-proof
kind: route
title: "Two free actions of a finite group on the same finite set with equally many orbits are conjugate by a permutation"
target: locally-finite-by-free-groups-are-lef
requires: []
---

Write the elements of `G` as `e f` with `e` in `H` and `f` in `F`, so `f e f^-1 = f(e)`. Let `K` be a finite subset of `G`. Only finitely many free generators occur in `K`; call them `g_1, ..., g_k`. We may replace `F` by the group they generate.

**1. Finitely many relations.** Write each `f` that occurs in `K` as a reduced word in the `g_i`. To multiply two elements of `K`, or to rewrite `k^-1 k'` for `k, k'` in `K` in the form `e f`, one moves finitely many elements of `H` past letters `g_i` or `g_i^-1`, one letter at a time. So one uses finitely many products in `H` and finitely many relations `g_i e g_i^-1 = g_i(e)`. Let `E_i` be a finite subgroup of `H` that contains all `e` for which such a relation with `g_i` is used. Let `E` be a finite subgroup of `H` that contains all `E_i`, all `g_i(E_i)` and all elements of `H` that occur. These exist because `H` is locally finite.

**2. The moves as permutations.** Let `E` act on the set `E` by left multiplication. Restricted to `E_i` this action is free, with `|E|/|E_i|` orbits. The action of `E_i` on the same set in which `e` acts as left multiplication by `g_i(e)` is free too, because `g_i` is injective, and has the same number of orbits. Two free actions of a finite group with equally many orbits are isomorphic. So there is a permutation `U_i` of the set `E` with

    U_i e U_i^-1 = g_i(e)      for all e in E_i.

**3. Seeing the free group.** Free groups are residually finite. So there is a finite quotient `P` of `F` in which no `f` other than 1 becomes trivial that occurs in some `k^-1 k' = e f` with `k, k'` in `K`.

**4. The map.** Let `Q` be the group of permutations of the finite set `E × P`. Let `e` in `E` act by left multiplication on the first factor. Let `g_i` act by `U_i` on the first factor and by left multiplication with its image on the second. For `k = e f` in `K` let `φ(k)` be the product of the permutation of `e` and the word `f` in the permutations of the `g_i`. All relations from step 1 hold exactly for these permutations. So `φ(k)φ(k') = φ(kk')` whenever `k, k', kk'` lie in `K`, and `φ(k)^-1 φ(k')` is the permutation that belongs to `e f = k^-1 k'`.

**5. Injective.** Let `k ≠ k'` and `k^-1 k' = e f`. If `f ≠ 1`, its permutation moves every point in the second factor, and `e` doesn't touch that factor. If `f = 1`, then `e ≠ 1`, and it moves every point in the first factor. So `φ(k) ≠ φ(k')`.

**6. Sofic and MF.** Take `K` closed under inverses and with 1 in it. By step 5 `φ(k)` has no fixed points for `k ≠ 1` in `K`. As permutation matrices, the `φ(k)` multiply exactly on `K`. A permutation matrix without fixed points has trace 0, so it has an eigenvalue with real part at most 0, and its distance from 1 is at least `√2`. QED
