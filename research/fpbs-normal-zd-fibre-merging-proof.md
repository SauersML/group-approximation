---
rg: 2
id: fpbs-normal-zd-fibre-merging-proof
kind: route
title: "Boxes in the fibres percolate, neighbouring fibre clusters touch, and indistinguishability leaves no second cluster"
target: fpbs-normal-zd-fibres-give-bounded-degree-spread-out-uniqueness
requires:
  - fpbs-spread-out-uniqueness-gives-sparse-spines
  - fpbs-burnside-embedding-input
  - fpbs-burnside-nonamenable-two-generator-input
---

*Where this comes from.* The claim named a proof page that was never on main. This proof was written anew on 16 December 2026, along the steps that the claim mentions. Notation as in the claim. Edges of `Cay(Gamma,T)` are `{x, xt}`, and `Gamma` acts on the left.

**Step 1 (one fibre: there is an infinite cluster).** Let `A = Z^d`, `L >= 2(d+1)`, `ℓ = floor(L/(d+1))` and `p > κ_d L^(-d)`. Divide `A` into boxes of side `ℓ`. For `z in Z^2` take the box at `(ℓ z_1, ℓ z_2, 0, ..., 0)`. Call `z` good if this box contains an open site.

- Two sites in the same box or in two neighbouring boxes differ by at most `(2ℓ - 1) + (d-1)(ℓ-1) <= (d+1)ℓ <= L` in the `l^1` norm. So they are equal or neighbours in `Cay(A, B_L \ {0})`.
- Boxes are good independently, with probability `1 - (1-p)^(ℓ^d) >= 1 - exp(-p ℓ^d)`. As `floor(x) >= x/2` for `x >= 1`, we have `p ℓ^d >= p L^d / (2(d+1))^d > c_0`. So the probability is larger than `1 - e^(-c_0) = π_2`.
- So the good `z` contain an infinite cluster of `Z^2` almost surely, and the open sites in its boxes lie in one infinite open cluster of `Cay(A, B_L \ {0})`.

**Step 2 (one fibre: there is only one).** `A` is amenable, so there is at most one infinite cluster (Burton and Keane). This is the only place where amenability is used.

From here on let `A` be any infinite finitely generated normal subgroup and `T_A`, `T`, `p` as in Theorem 2. For Theorem 1 take `T_A = B_L \ {e}` and `T = T_L`. This is allowed: `T_L` is symmetric, does not contain `e`, and contains `T_A` and `S \ A`.

**Step 3 (all fibres).** The coset `gA` with the edges `{x, xt}`, `t in T_A`, is a copy of `Cay(A,T_A)`. So almost surely each coset has exactly one infinite `T_A`-cluster. Call it `U_(gA)`. The probability `θ = P(x in U_(xA))` is positive and does not depend on `x`.

**Step 4 (neighbouring fibres touch).** Let `s in S \ A`. By normality `x -> xs` maps `gA` onto the coset `gsA`, which is different from `gA`. For `x in gA` let `E_x` be the event that `x in U_(gA)` and `xs in U_(gsA)`. The two parts depend on different sites, so `P(E_x) = θ^2 > 0`. The group `A`
acts on the left and maps each of the two cosets to itself, because `a gA = g (g^(-1) a g) A = gA`. It moves the labels of these two cosets, which are independent, with infinite orbits only. So this action is ergodic. The event "some `E_x` happens" is invariant and has positive probability, so it has
probability 1. Then `x` and `xs` are open and joined by an edge of `T`, and `U_(gA)` and `U_(gsA)` lie in the same open cluster of `Cay(Gamma,T)`. Since `S` generates `Gamma`, all `U_(gA)` lie in one open cluster `U`. It is defined by a rule that commutes with `Gamma`, so it is a factor of the labels.

**Step 5 (no other infinite cluster).** For `p = 1` this is clear; let `p < 1`. The property "contains an infinite `T_A`-cluster of some coset `gA`" of clusters is invariant under `Gamma`. `Gamma` acts on `Cay(Gamma,T)` transitively, and it is discrete, hence closed and unimodular. Site percolation is
insertion tolerant. By the theorem of Lyons and Schramm ([*Indistinguishability of percolation clusters*](https://arxiv.org/abs/math/9811170), Theorem 3.3, stated there for bond percolation, with the remark after it: "Similar statements hold for site and mixed percolations and the proofs go along the same lines"), almost surely all infinite clusters have the
property or none has it. `U` has it. So each infinite cluster contains some `U_(gA)`, and is `U`.

Steps 1 to 5 prove Theorem 1 and the first and the third item of Theorem 2. The second bound in Theorem 1 follows from `|T_L| <= (2|S|+1)(2L+1)^d <= (2|S|+1) 3^d L^d`.

**Step 6 (the spine).** This is the second item of Theorem 2. In Steps 2 to 4 of `fpbs-spread-out-uniqueness-gives-sparse-spines-proof`, put `U` in place of the infinite cluster, `S'` in place of `S`, `L'` in place of `L`, and `b = 1`. These steps use only that `U` is an equivariant function of the labels, that it consists of open
sites, that it is infinite, and that it is connected by edges of `T`. The density is at most `p + p^2 |T| (L' - 1)`.

**Corollary 3.** `T_L` lies in the ball of radius `L + 1` of `S'`. So with `p_L = 2 κ_d L^(-d)` and `L` large, `p_L^2 |T_L| L <= 4 κ_d^2 L^(-2d) (2|S|+1) 3^d L^d L`, which is the stated bound and tends to 0, because `d >= 2`. Now apply Corollary B of `fpbs-spread-out-uniqueness-gives-sparse-spines` with `S'`. By Step 6 with `L' = L + 1` the density of the spines is `O(L^(1-d))`.

**Corollary 4.** The first item is Theorem 1, together with `p_c^site >= 1/(|T|-1)`, which holds in every graph of degree `|T|`. The second item is Corollary C of `fpbs-spread-out-uniqueness-gives-sparse-spines`, with `c = min(ε_0/2, (ε_0/2)^(1/2))`.

**Proposition 5.** (D1) For `p < 1` there are almost surely `L` closed sites in a row on both sides of each point, and no edge of length at most `L` jumps over them. (D2) In a Tarski monster all proper subgroups are finite. In a free Burnside group of large odd exponent, each infinite subgroup is not cyclic, so it contains a
nonamenable free Burnside group (`fpbs-burnside-embedding-input`, `fpbs-burnside-nonamenable-two-generator-input`) and is not amenable. So Step 2 is not available there. ∎

**Reading.** One AI agent that had not written this read the proof line by line on 16 December 2026 and found no gap. Its remarks on the wording are worked in and have not been read again. See the review of this route.
