---
rg: 2
id: calming-machines-reverse-in-finite-dimension
kind: claim
title: If a group element makes every slowly moving vector slower by a fixed factor, then in finite dimension it permutes the almost fixed vectors, and what it could only do irreversibly dies in every MF quotient
distinct_from:
  kazhdan-asymptotic-commutant-transport: that is the case of a Kazhdan subgroup compressed by a conjugation; here property (T) is replaced by one inequality, which also holds in groups with cheap copies.
  two-tapes-finite-angle: that is a leakage estimate for one configuration of copies, with explicit constants; this is the statement behind it for every machine, with a spectral gap.
artifacts:
  - notes/new-branches/laws-of-finiteness.md
---

For a finite set `S` in a group `G`, a unitary representation of `G` and a vector `v` put `E_S(v) = (Σ_(s ∈ S) |sv - v|^2)^(1/2)`.

**Definition.** Let `S ⊆ G` be finite and `g ∈ G`. The pair `(S, g)` is a *calming machine* if there are a finite real combination `Λ` of elements of `G` with coefficient sum `1`, a number `θ < 1` and a number `K`, such that in every unitary representation of `G` and for every vector `v`

    |Λv - v| ≤ K E_S(v)      and      E_S(g^(-1) Λ v) ≤ θ E_S(v).

So a vector that moves slowly under `S` can be corrected a little, and after applying `g^(-1)` it moves slower by the factor `θ`. In particular a vector fixed by `A = ⟨S⟩` is sent by `g^(-1)` to a vector fixed by `A`. So `gAg^(-1) ≤ A`: take `δ_A` in `ℓ²(G/A)`. In infinite dimension the converse can fail: then the machine runs in one direction only.

**Theorem.** Let `(S, g)` be a calming machine in a countable group `G`, `A = ⟨S⟩`, and let `π_n : G -> U(H_n)` be maps to unitary groups of finite-dimensional Hilbert spaces with `‖π_n(h)π_n(k) - π_n(hk)‖ -> 0` for all `h, k ∈ G`.

1. *Gap.* There is `α_0 > 0` such that for every `β` with `0 < β < α_0` and all large `n` the operator `Δ_n = Σ_(s ∈ S) (π_n(s) - 1)^*(π_n(s) - 1)` has no eigenvalue in `(β^2, α_0^2]`.
2. *Reversibility.* Let `v_n ∈ H_n` be unit vectors with `|π_n(a)v_n - v_n| -> 0` for all `a ∈ A`. Then the unit vectors `π_n(g)v_n` and `π_n(g)^(-1)v_n` have the same property.

**Corollary (laws of kind MF).** Let `(S, g)` be a calming machine in `G`, `A = ⟨S⟩`, `x ∈ G` an element that commutes with `A`, `y = gxg^(-1)`, and `h ∈ A`.

1. If `z = [y, hyh^(-1)]` or `z = [h, y]` is central in `G` and of finite order, then every homomorphism from `G` to an MF group kills `z`.
2. If `y` has odd order and `hyh^(-1) = y^(-1)`, then every homomorphism from `G` to an MF group kills `y`.

**Special cases.** *Kazhdan subgroups:* if `A = ⟨S⟩` has property (T) and `gAg^(-1) ≤ A`, then `(S, g)` is a calming machine; this case is known (`kazhdan-asymptotic-commutant-transport` and the results quoted there). *Cheap copies:* `cheap-copies-give-a-calming-machine`; this covers Brin's group `2V` and the group of lamps and rooms. (The theorem there, that copies give a machine, does not use this page; only its examples do.)

**Limits.**

- *The operator norm is needed.* The sofic group `W` of `sofic-non-mf-witness` has a calming machine (a compressed Kazhdan subgroup) and an element `z ≠ 1` as in 1. So part 1 of the corollary fails for approximations in the average norm.
- *Some groups have no irreversible machine:* `a-t-menable-groups-have-no-one-way-machine`.
