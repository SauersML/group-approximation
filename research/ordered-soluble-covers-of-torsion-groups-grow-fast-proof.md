---
rg: 2
id: ordered-soluble-covers-of-torsion-groups-grow-fast-proof
kind: route
title: "Proof: all jumps of the order are central, so the group is approximated by nilpotent groups, and these cannot get longer for ever"
target: ordered-soluble-covers-of-torsion-groups-grow-fast
requires: []
---

Let `Γ` be as in the theorem, with a fixed two-sided order. Write `|g|` for the larger one of `g` and `g^-1`. For `x > 1` let

```text
C(x) = { g : |g| <= x^m for some m },      D(x) = { g : |g|^m < x for all m }.
```

**Standard facts.** `C(x)` and `D(x)` are convex subgroups. (For `D(x)`: if `1 <= a <= b`, then `ab <= b^2`, so `(ab)^m <= b^(2m)`.) Any two convex subgroups are comparable by inclusion. `D(x)` is normal in `C(x)`, and `C(x)/D(x)` is isomorphic, with its order, to a subgroup of the real numbers (Hölder). If a power of `g` is in a convex subgroup, so is `g`. If `C` is a convex normal subgroup, `Γ/C` has a two-sided order, so it is torsion-free.

## Step 1. Convex subgroups are normal, and jumps are central

Let `g` be in `Γ`, `x > 1`, and `x_i = g^i x g^-i`. A word of length `m` in the letters `a = g` and `b = xg`, with `e_i = 0` if letter number `i+1` is `a` and `e_i = 1` if it is `b`, has the value

```text
x_0^(e_0) x_1^(e_1) ... x_(m-1)^(e_(m-1)) g^m.                              (1)
```

**Convex subgroups are normal.** Every convex subgroup is a union of groups `C(x)`, so let us look at one of these. Suppose that `g C(x) g^-1 = C(x_1)` is not `C(x)`. After exchanging `g` and `g^-1`, if necessary, `C(x)` is a proper subgroup of `C(x_1)`. So `C(x_0) < C(x_1) < C(x_2) < ...`, and `C(x_i) <= D(x_(i+1))`.

- *Different words of the same length have different values.* Suppose that two are equal. Cancel `g^m` and the common factors at the right end. Then there is an `i` with `u x_i = v`, or the same with the sides exchanged, where `u` and `v` are products of elements `x_j` with `j < i`. If `i = 0`, this says `x = 1`, against `x > 1`. If `i > 0`, then `x_i` is in `C(x_(i-1)) <= D(x_i)`, which is impossible.
- *Words of different length.* Let `w` and `w'` be words of different length with the same value. Then `w w'` and `w' w` have the same value and the same length, so they are the same word. So `w` and `w'` are powers of one word `u`, with different exponents. So a power of `u` has the value 1, and as `Γ` is torsion-free, `u` has the value 1. Let `k >= 1` be the length of `u`. By (1) `g^k` is in `C(x_(k-1))`, so `g` is in it. Then `g C(x_(k-1)) g^-1 = C(x_(k-1))`, but it is `C(x_k)`, a contradiction.

So `a` and `b` generate a free subsemigroup, a contradiction.

**Jumps are central.** Now `C(x)` and `D(x)` are normal in `Γ`. Conjugation by `g` preserves the order on `C(x)/D(x)`, a subgroup of the real numbers, so it is the multiplication by a number `λ > 0`. Suppose that `λ != 1` for some `g`. Replace `g` by a power, positive or negative, such that `λ >= 2`. Let `r > 0` be the number of `x`.

- *Same length:* the part of (1) before `g^m` is in `C(x)`, and its number is `r (e_0 + e_1 λ + ... + e_(m-1) λ^(m-1))`. As `λ >= 2`, `1 + λ + ... + λ^(i-1) < λ^i`, so different words have different numbers.
- *Different length:* as before, some word of length `k >= 1` has the value 1, so `g^k` and `g` are in `C(x)`. As `C(x)/D(x)` is abelian, `λ = 1`, a contradiction.

So again there would be a free subsemigroup. So `C(x)/D(x)` is in the centre of `Γ/D(x)`.

## Step 2. A chain of nilpotent quotients

Suppose that `Γ` is not nilpotent. We construct convex normal subgroups `Γ = C_0 > C_1 > C_2 > ...` such that every `Γ/C_i` is nilpotent and torsion-free, and `C_i/C_(i+1)` is infinite.

Let `C_i` be given. It is not 1, because `Γ` is not nilpotent. `Γ/C_i` is a finitely generated nilpotent group, so it is finitely presented, and `C_i` is the normal closure of finitely many elements `y_1, ..., y_s` in `Γ`. Let `x` be the largest of the `|y_j|`. Then `C(x)` is normal, it contains all `y_j`, and it is contained in the convex group `C_i`. So `C(x) = C_i`. Let `C_(i+1) = D(x)`. By step 1 `C_i/C_(i+1)` is central in `Γ/C_(i+1)`. So `Γ/C_(i+1)` is nilpotent, and `C_i/C_(i+1)` is a nontrivial subgroup of the real numbers.

## Step 3. The chain must stop

Let `d` be the derived length of `K`, and `N_i = Γ/C_i`. The image `K_i` of `K` in `N_i` is soluble of length at most `d`, and `N_i/K_i` is a finitely generated nilpotent torsion group, so it is finite. `N_i` is torsion-free and nilpotent, so `N_i` and its subgroup `K_i` of finite index have the same Malcev completion, and `N_i` is soluble of length at most `d` too.

Let `I` be the intersection of all `C_i`. Then `Γ/I` is soluble. It is finitely generated, and it contains no free subsemigroup of rank 2, because such a subsemigroup would lift to `Γ`. By Rosenblatt's theorem `Γ/I` is virtually nilpotent. So it has finite Hirsch length `h`. But its quotient `Γ/C_(h+1)` has Hirsch length at least `h + 1`, a contradiction. QED

## Both hypotheses are needed

*(Written by ref-machines, read by up-machines and ga-l2. The idea and the main tool are due to E. Golod, 1964.)*

**A finitely generated example.** *There is a group with three generators and a two-sided order that is not nilpotent, and in which any two elements generate a nilpotent group.*

*The algebra.* Let `T` be the free associative algebra over the rational numbers on `x, y, z`, and `T_+` the set of its elements without constant term. By Golod and Shafarevich `T` modulo homogeneous relations, `r_i` of them in degree `i >= 2`, has infinite dimension if `r_i <= e^2 (3-2e)^(i-2)` for all `i`, for some `e` with `0 < e < 1`. Take `e = 1/4`; then the bound is `2.5^(i-2)/16`. There are only countably many pairs `(a,b)` of elements of `T_+`. Let `a` and `b` have degree at most `m`. There are `2^N` products of length `N` in `a` and `b`. Take all their homogeneous parts as relations. They have degrees from `N` to `mN`, with at most `2^N` in each degree, and this is below the bound if `N` is large. Do this for all pairs, one after the other, with `N` so large that the ranges of degrees do not meet. The quotient `E` is graded and has infinite dimension, and any two elements of its part `E_+` of positive degree generate a nilpotent algebra.

*The group.* Every element of `E_+` is nilpotent, so `1 + E_+` is a group. Let `Γ` be generated by `1+x`, `1+y`, `1+z`.

- *Two elements.* `1+a` and `1+b` lie in `1+B`, where `B` is the nilpotent algebra generated by `a` and `b`. So they generate a nilpotent group.
- *Order.* Choose an order on the vector space of each degree. Call `g != 1` positive if the part of lowest degree of `g - 1` is positive. This part does not change if `g` is conjugated, and products of positive elements are positive. So this is a two-sided order.
- *Not nilpotent.* Suppose that `Γ` is nilpotent. It is finitely generated, so it is generated by elements `z_1, ..., z_k` such that each `z_i` is central modulo the normal subgroup generated by `z_1, ..., z_(i-1)`. `E` is generated as an algebra by the generators of `Γ`. So `z_i - 1` is central in `E` modulo the ideal generated by `z_1 - 1, ..., z_(i-1) - 1`, and it is nilpotent. So the ideal generated by all `z_i - 1` is nilpotent. It contains `x, y, z`, so it is `E_+`. But a finitely generated nilpotent algebra has finite dimension, a contradiction.
- *Exponential growth* (ga-l2). So `Γ` is no group of intermediate growth. The products of length at most `n` of `1+x`, `1+y`, `1+z` span all monomials of degree at most `n`, because `x = (1+x) - 1`. So the ball of radius `n` in `Γ` has at least `dim(E_0 + ... + E_n)` elements. By Golod and Shafarevich `dim E_n` is at least the coefficient of `t^n` in `(1 - 2.5t)/(1 - 2.75t)^2`, and this is `2.75^n (1 + n/11)`.

**An example that is soluble but not finitely generated.** The groups `Z^c x| Z` of the claim page are torsion-free and nilpotent, so they have two-sided orders, and so has their direct sum. The sum is metabelian. Any two of its elements lie in the sum of finitely many of these groups, so they generate a nilpotent group. The nilpotency class of `Z^c x| Z` grows with `c`, so the sum is not nilpotent.
