---
rg: 2
id: core-with-petals-and-selector-cover-thresholds-proof
kind: route
title: "A common core with many disjoint petals makes every union bound expensive"
target: core-with-petals-and-selector-cover-thresholds
requires: []
---

Notation as on the page of the claim. Fix a real number `M_0 ≥ 1`.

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
