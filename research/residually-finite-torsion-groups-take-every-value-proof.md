---
rg: 2
id: residually-finite-torsion-groups-take-every-value-proof
kind: route
title: All relations in the construction are powers whose exponents may be multiples of any number, so finite quotients chosen at every stage survive in the limit
target: residually-finite-torsion-groups-take-every-value
requires:
  - torsion-groups-have-every-first-l2-betti-number
---

[T] is the page `torsion-groups-have-every-first-l2-betti-number-proof`. We use its construction (Lemma 5, Proposition 6, Step 6), not only its result; `𝒱`, marked groups and the sets `𝒜_m` are as there. The *exponent* of a finite group `Q` is the least `e ≥ 1` with `q^e = 1` for all `q ∈ Q`.

## Two remarks on [T]

**(R1)** *Let `e ≥ 1`. In the part "Torsion" of Step 6 of [T] one can take `M` to be a multiple of `e`.* Let `M_0 ≥ 1` be such that `⟨f^(M_0)⟩` is normal in `E(f)` and lies in the subgroup `Ė(f)` of [T]. For every multiple `M` of `M_0` the subgroup `⟨f^M⟩` is characteristic in `⟨f^(M_0)⟩`, so it is also normal in `E(f)` and lies in `Ė(f)`. So every large multiple `M` of `M_0` can be used in [T]. Take a large common multiple of `M_0` and `e`.

**(R2)** *Let `e ≥ 1`. In Proposition 6 of [T] one can take `n` to be a multiple of `e`.* There `n ≥ 20` is any multiple of the index of `Ḣ` in `H` with `1/n < η/2`. Take a multiple of this index and of `e`.

So in both parts of the step from `K_m` to `K_(m+1)` the new group arises from `K_m` by adding finitely many relations `v^N = 1`, with words `v` and with exponents `N` that are multiples of any number given before the step. In the part "Descent" Proposition 6 is applied finitely many times, each time with its own `n`, and the groups `K^j` in it are `K/⟨⟨(u^i g)^n, i ∈ {i_1, ..., i_j}⟩⟩`.

## The construction

Let `0 ≤ x < d - 1`. We construct `F_d = K_0 -> K_1 -> K_2 -> ...` as in Step 6 of [T], and at every stage also a finite quotient. Suppose that `K_m ∈ 𝒱` is given. It is residually finite. So there is a finite quotient `π_m : K_m -> Q_m` such that no nontrivial element of `K_m` of length at most `m` (in the given generators) lies in the kernel. Let `e_m` be the product of the exponents of `Q_0, ..., Q_m`. In the step from `K_m` to `K_(m+1)` let all exponents be multiples of `e_m`; this is possible by (R1) and (R2).

**Every `Q_j` is a quotient of every `K_m`, `m ≥ j`, compatibly with the marking.** For `m = j` this is the choice of `Q_j`. If it holds for `m`, then the relations `v^N = 1` that are added to `K_m` hold in `Q_j`, since `N` is a multiple of `e_m` and so of the exponent of `Q_j`. So `K_m -> Q_j` factors through `K_(m+1)`.

Let `T` be the direct limit of the `K_m`. By [T] it is an infinite torsion group with `d` generators, and `β(T) = x`. By the last paragraph `Q_j` is a quotient of `T`, for every `j`.

**`T` is residually finite.** Let `1 ≠ t ∈ T`, and let `w` be a word of length `r` that represents `t`. Then `w ≠ 1` in `K_r`, since `T` is a quotient of `K_r`. By the choice of `Q_r` the image of `w` in `Q_r` is not trivial. This image is also the image of `t` under `T -> Q_r`. ∎

## The Corollary

Every subgroup `Γ` of finite index in `T` is a finitely generated torsion group. So its abelianization is finite, and `b_1(Γ) = 0`. ∎

*The remarks on the claim page* (not needed for the theorem). A group with `d` generators and `β = d - 1` is free on them (Step 7 of [T]). The groups of this page and those of `simple-torsion-groups-have-every-l2-betti-number` are limits of residually finite groups `K_m` with `d` generators. For every `r` the ball of radius `r` in the limit is the ball in some `K_m`, and this is the ball in a finite quotient of `K_m`. So the limit is a limit of finite marked groups, and such groups are sofic. ∎
