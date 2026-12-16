---
rg: 2
id: torsion-groups-built-by-a-program-l2-values-proof
kind: route
title: Every property used in the construction of the torsion groups can be confirmed by a finite computation, so a program can search for the next group and always finds it
target: torsion-groups-built-by-a-program-l2-values
requires:
  - torsion-groups-have-every-first-l2-betti-number
---

[T] is the page `torsion-groups-have-every-first-l2-betti-number-proof`. `β_1` is the first L2-Betti number.

## Step 1. What a program can confirm

We say that a property of finite data is *confirmable* if there is a program that stops exactly when the property holds. Then for finitely many confirmable properties, and a set of candidates that can be listed, a program finds a candidate that has all of them, if there is one: it runs all tests on all candidates in turn.

Let `𝒱` be as in [T]: hyperbolic, virtually special (a subgroup of finite index is the fundamental group of a compact special cube complex), not virtually cyclic, no nontrivial finite normal subgroup. Groups are given by finite presentations with `d` generators. For the presentation of `K` let `D` be the matrix of the relators, as in [T], so that `ker D(K) = Z(K)`, the space of 1-cocycles with values in `ℓ²K`, and `dim ker D(K) = 1 + β_1(K)` if `K` is infinite, `1 - 1/|K|` if `K` is finite.

1. *Hyperbolic* is confirmable, and the program then finds a hyperbolicity constant `δ` and a solution of the word problem (Papasoglu, *An algorithm detecting hyperbolicity*).
2. *Virtually special* is confirmable. List all subgroups of finite index with finite presentations (Reidemeister and Schreier), all finite cube complexes that are nonpositively curved and special (this can be checked on a finite complex), and all pairs of maps between generators; confirm that a pair gives inverse isomorphisms. The last is possible since the consequences of finitely many relations can be listed.
3. *No nontrivial finite normal subgroup* is confirmable for hyperbolic groups with known `δ`. Every finite subgroup is conjugate to a subset of a ball around 1 whose radius can be computed from `δ`. A finite normal subgroup is equal to its conjugates, so it lies in this ball itself. Check all finite subsets of the ball.
4. *The number `β_1(K)`, for infinite `K ∈ 𝒱`, can be computed with any prescribed error.* The word problem is solvable, and `K` is residually finite. Let `c ≥ 2` be an integer with `||D(L)^* D(L)|| ≤ c` for every group `L` with `d` generators; the sum of the absolute values of all coefficients in `D^* D`, or 2 if this is larger, will do. Let `μ` be the spectral measure of `D(K)^* D(K)`. Its total mass is `d`, and it lives on `[0, c]`. Let `t_N` be the trace of `(1 - D^* D/c)^(2N)` over `K`. It is a rational number, and it can be computed with the word problem. Then `μ({0}) ≤ t_N`. As `K` is residually finite, `∫_(t > 0) log t dμ ≥ 0` (Lück). So `μ((0, λ]) log(1/λ) ≤ d log c` for `0 < λ < 1`, and

       t_N - d log c/log(1/λ) - d (1 - λ/c)^(2N)  ≤  μ({0}) = dim ker D(K)  ≤  t_N.

   Choose first `λ` and then `N`.
5. So, once `K` is confirmed to be hyperbolic and virtually special, for a computable real number `y ≥ 0` *"`K` is infinite and `β_1(K) > y`"* is confirmable: it means `dim ker D(K) > 1 + y`, since for finite `K` the dimension is less than 1; item 4 computes `dim ker D(K)` also for finite `K`. In the same way "`β_1(K) < y`" is confirmable for infinite `K`. If `β_1(K) > 0`, then `K` is not virtually cyclic.
6. *A finite set that controls later values.* Let `K ∈ 𝒱` and `ε > 0` rational. By item 4 there is `N` with `t_N < 1 + β_1(K) + ε`, and a program can find it. Let `𝒜` be the finite set of all elements of `K` that are given by the words in the coefficients of `(1 - D^* D/c)^(2N)`. *Every infinite quotient `K'` of `K` such that no nontrivial element of `𝒜` dies in `K'` has `β_1(K') < β_1(K) + ε`.* Indeed the trace of `(1 - D^* D/c)^(2N)` over `K'` is the same number `t_N`, because the same words of this finite list are trivial. Cocycles of `K'` lie in `ker D(K')`. So `1 + β_1(K') ≤ dim ker D(K') ≤ t_N`.

## Step 2. The construction

Let `0 ≤ x < d - 1` be computable, and let `f_1, f_2, ...` be a list of all words in the `d` generators. A program constructs quotients `F_d = K_0 -> K_1 -> K_2 -> ...` in `𝒱`, each by adding finitely many relations to the one before, and finite sets `𝒜_m ⊆ K_m`, such that

- `x < β_1(K_m)`, and `β_1(K_m) < x + 2^(1-m)` for `m ≥ 1`;
- `f_m` has finite order in `K_m` for `m ≥ 1`;
- `𝒜_m` contains all elements of length at most `m`, the images of `𝒜_0, ..., 𝒜_(m-1)`, and a set as in item 6 for `K = K_m`, `ε = 2^(-m)`;
- no nontrivial element of `{ab^(-1) : a, b ∈ 𝒜_m}` dies in `K_(m+1)`. So `K_m -> K_(m+1)` is injective on `𝒜_m`.

Suppose that `K_m` and `𝒜_m` are found. The program lists all finite sets of words, adds each of them to the relations of `K_m`, and looks for a group `K_(m+1)` with the required properties. All of them are confirmable: membership in `𝒱` and the bounds for `β_1` by items 1 to 5, finite order of `f_(m+1)` by listing the consequences of the relations, and the last property by the word problem in `K_m` and `K_(m+1)`.

*Such a group exists.* This is Step 6 of [T] ("Torsion" and "Descent"). It starts from any `K_m ∈ 𝒱` with `β_1(K_m) > x` and any finite subset of `K_m`. It gives a quotient in `𝒱` by finitely many relations that is injective on this subset, in which `f_(m+1)` has finite order, and with `x < β_1 ≤ x + 2^(-m-1)`. So the search stops.

Let `T` be the direct limit of the `K_m`. It has `d` generators, and it is a torsion group. It is infinite: otherwise it would be finitely presented and equal to `K_m` for large `m`, but the `K_m` are infinite. The maps `K_m -> T` are injective on `𝒜_m`.

*Word problem.* A word of length `r` is trivial in `T` if and only if it is trivial in `K_r`, because `𝒜_r` contains 1 and the element given by the word. The program constructs `K_r` and decides this.

*Value.* By semicontinuity ([T], Lemma 1(b)) `β_1(T) ≥ limsup β_1(K_m) ≥ x`. By item 6, `β_1(T) < β_1(K_m) + 2^(-m) < x + 2^(1-m) + 2^(-m)` for all `m ≥ 1`. So `β_1(T) = x`. ∎

(Item 6 is used for the quotient `T` of `K_m`, which need not be finitely presented; nothing in it needs this.)
