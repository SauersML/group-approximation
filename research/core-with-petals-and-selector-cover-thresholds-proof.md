---
rg: 2
id: core-with-petals-and-selector-cover-thresholds-proof
kind: route
title: "A common core with many disjoint petals makes every union bound expensive"
target: core-with-petals-and-selector-cover-thresholds
requires: []
---

Notation as on the page of the claim. Steps 1 to 3 give, with our constants and for a slightly smaller class, the example of Exercise 13.4.3 in Talagrand's book of 2021. Steps 4 to 7 are the addition. Fix a real number `M_0 ≥ 1`.

**The class.** Let `n` be a whole number with `n ≥ M_0 + 1`, and let `m` be a whole number with

`m ≥ n^3`, `m ≥ 2 M_0`, `m > (2 M_0)^(M_0)`.

Put `p = 1/m`. Let `J_0` have `m` points, let `C_1, ..., C_N` with `N = m^2` have `n` points each, all disjoint, and let `S` be their union. Let `A = { J_0 ∪ C_i : i = 1, ..., N }`.

## Step 1: the expectation is between 1 and 4

`sup_(J in A) |J ∩ X| = |J_0 ∩ X| + max_i |C_i ∩ X|`, and `E|J_0 ∩ X| = pm = 1`. For whole `t ≥ 1`, `P(|C_i ∩ X| ≥ t) ≤ binom(n,t) p^t ≤ (np)^t / t!`. Since `np ≤ 1`,

`E max_i |C_i ∩ X| ≤ 2 + Σ_(t ≥ 3) N (np)^t / t! ≤ 2 + N (np)^3 = 2 + n^3/m ≤ 3`.

So `1 ≤ E_p(A) ≤ 4`.

## Step 2: every admissible class B is too expensive

Let `0 < M ≤ M_0`, and let `B` satisfy (1). For each `i` choose one `J` in `B` with `|(J_0 ∪ C_i) \ J| ≤ M`. Let `k_J` be the number of indices `i` for which `J` was chosen. Then `Σ_J k_J = N`.

Let `k = k_J ≥ 1`. The set `J` contains at least `m - M` points of `J_0`, and at least `n - M ≥ 1` points of each of its `k` petals. With `c = 1 - M_0/m`, which lies in `[1/2, 1]`, we get

`p|J| ≥ c + kp`.

**Case `M ≥ 1`.** We claim `(c + kp)^M ≥ kp c^M`. If `kp ≤ 1`, the left side is at least `c^M`. If `kp > 1`, then `c + kp > 1`, so the left side is at least `c + kp ≥ kp`. In both cases the claim follows, because `c ≤ 1`. Summing over `J`,

`Σ_(J in B) (p|J|/M)^M ≥ (c/M)^M p Σ_J k_J = m (c/M)^M`.

The function `M -> (c/M)^M` decreases on `[1, ∞)`, since the derivative of its logarithm is `log(c/M) - 1 < 0`. So the sum is at least `m (c/M_0)^(M_0) ≥ m (2 M_0)^(-M_0) > 1`, and (2) does not hold.

**Case `M < 1`.** Now `M^(-M) ≥ 1`, and `x -> x^M` is subadditive. So the sum is at least

`Σ_J (k_J p)^M ≥ (p Σ_J k_J)^M = m^M > 1`,

and again (2) does not hold. This proves the theorem.

## Step 3: the constants in 5.2 and 5.3

**Conjecture 5.3.** Given `L`, take `M_0 = max(1, 4L)`. Then `M = L E_p(A)` lies in `(0, M_0]`, so no class `B` exists.

**Conjecture 5.2.** Given `L`, take `M_0 = 4L + 1`. If `M ≥ 1` and `A_1`, `A_2` are as in the definition of `Ψ(A)`, then `B = A_2` satisfies (1) and (2) for this `M`, because `|I \ I_2| ≤ |I_1| ≤ M`. So `M > M_0`, and `Ψ(A) ≥ 4L + 1 > L E_p(A)`.

(If somebody reads the sum in the definition of `Ψ` as a sum over all of `A`, not over `A_2`, the answer is the same: for `1 ≤ M ≤ M_0` that sum is `N ((1 + np)/M)^M ≥ m^2 M_0^(-M_0) > 1`.)

## Step 4: size of the gap

Given a large `m`, take the largest whole `M_0` with `(2 M_0)^(M_0) < m`. It is of order `log m / log log m`, so `n = M_0 + 1` satisfies `n^3 ≤ m`, and `m ≥ 2 M_0`. Here `|S| = m + n m^2`, so `log|S|` is of order `log m`. Then `E_p(A) ≤ 4`, while `Ψ(A) ≥ M_0` is at least a constant times `log|S| / log log|S|`.

## Step 5: the pairs for this class

Take the pairs `(J_0, 3)` and `(C_i, 3)`. A subset of `J_0 ∪ C_i` with at least 5 points has at least 3 points in `J_0` or at least 3 points in `C_i`. The cost is

`binom(m,3) p^3 + N binom(n,3) p^3 ≤ 1/6 + n^3/(6m) ≤ 1/3`.

## Step 6: Theorem 2

**The class.** Let `D = max(2, ⌈M_0⌉)`, `d_0 = 0` and `d_i = D^(i-1)` for `1 ≤ i ≤ q`. Let `K` be a large whole number and `p = K^(-(d_q + 1))`. Take a tree with levels `0, ..., q` and `T_i = K^(3 d_i)` nodes on level `i`, where all nodes of one level have the same number of children. Each node on level `i` gets its own set of `n_i = K^(d_q + 1 - d_i)` points, all disjoint. `A` consists of the unions along the paths from the root to the leaves. Put `ε_i = p n_i = K^(-d_i) ≤ 1`.

**The expectation.** The root gives exactly 1. As in Step 1, a level `i ≥ 1` gives at most `2 + T_i ε_i^3 Σ_(t ≥ 3) 1/t! ≤ 3`. So `1 ≤ E_p(A) ≤ 3q + 1`.

**No mixture.** Suppose there are classes `A_j` and numbers `M_j` as in the theorem, and let `K ≥ 2 M_0`. Then `n_i ≥ K ≥ 2 M_0`. Let `I` be the set of a leaf, `I ⊂ I_0 ∪ ... ∪ I_q`. On each level `i` the set `I_0` contains at most half of the points of the node of `I`, so some `I_j` with `j ≥ 1` contains at least `n_i/(2q)` of them. There are `q + 1` levels and `q` values of `j`, so two levels `i < i'` have the same `j`. There are `t = q^2 (q+1)/2` possible triples `(i, i', j)`. Fix one that serves at least a share `1/t` of the leaves. The paths of these leaves meet at least `T_(i')/t` nodes of level `i'`. For each such node choose one of the leaves and its set `J = I_j` in `A_j`. If `J` was chosen for `k_J ≥ 1` nodes, then `p|J| ≥ (ε_i + k_J ε_(i'))/(2q)`.

As in Step 2, `(ε_i + k ε_(i'))^M ≥ k ε_(i') ε_i^M` for `M ≥ 1`. So with `M = M_j`

`Σ_(J in A_j) (p|J|/M)^M ≥ (2qM)^(-M) ε_i^M ε_(i') T_(i')/t = (2qM)^(-M) K^(2 d_(i') - M d_i)/t`.

Since `d_(i') ≥ M_0 d_i` and `d_(i') ≥ 1`, the exponent of `K` is at least 1. So the sum is at least `K / (t (2q M_0)^(M_0))`, which is above 1 for large `K`. QED

## Step 7: why the tree does not answer Talagrand's question

Let `G` consist of the own sets of all nodes. Every member of `A` is a union of `q + 1` of them. With `S = 4`

`Σ_(J in G) (p|J|/4)^4 = Σ_i T_i ε_i^4 / 256 = (1 + Σ_(i ≥ 1) K^(-d_i)) / 256 ≤ (1 + q/K)/256 ≤ 1` for `K ≥ q`.

So `n S(G) + m ≤ 4(q + 1)` with `n = q + 1` and `m = 0`.

On the other side `E_p(A) ≥ 1 + q/2` for large `K`. The root gives 1 on average. Walk down from the root, and on each level go to a child whose own set meets `X`, if there is one, and to any child if not. A node on level `i - 1` has `K^(3(d_i - d_(i-1)))` children. The own set of a child meets `X` with probability `1 - (1-p)^(n_i) ≥ 1 - e^(-ε_i) ≥ ε_i/2`. So the expected number of children with this property is at least `K^(2 d_i - 3 d_(i-1))/2`. The exponent is 2 for `i = 1`, and `(2D - 3) d_(i-1) ≥ 1` for `i ≥ 2`. The children are independent of each other and of the choices above them. So the walk finds a point of `X` on level `i` with probability at least `1 - e^(-K/2) ≥ 1/2`.

Hence `n S(G) + m ≤ 8 E_p(A)` for these classes.
