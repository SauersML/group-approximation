---
rg: 2
id: a-price-for-the-surface-makes-the-density-jump
kind: claim
title: "Particles in space with a hard core and a force of finite range: if every piece of the dense phase pays enough for its outer surface, the density jumps at one chemical potential"
---

**If a piece of the dense phase costs enough for each particle on its outer surface, then the density jumps:** below one chemical potential it is almost zero, above it is almost that of the dense phase. This turns a statement about single pieces into one about the whole system.

**Why it should be so.** Compare a piece of crystal with gas in the same space. If both have the same pressure, the volumes cancel and only the surface is left, which is dear. So where the two pressures meet, the gas is still thin. Beyond this point the crystal is a lower bound for the pressure, with a much larger slope.

The idea is old: Pirogov and Sinai (1975/76), and Zahradník (1984) for cutting off the weights. Nothing here is claimed as new. AI agents wrote the proof, and an AI agent read it. No person has read it yet.

## Setting

Particles in R³ with a hard core of diameter `r₀`, a force of range `R ≥ r₀`, and energy at least `-B` per particle. Temperature 1, activity `e^μ`.

- `b(X)` = union of the open balls of radius `R/2` around the particles of `X`. Its components are the *pieces*. Different pieces don't interact.
- For a piece `C` with `N(C)` particles and energy `E(C)`: its *holes* `H_1, ..., H_k` are the bounded components of the complement of `b(C)`, without their boundary, and `f(C)` is `b(C)` with the holes filled. `D(C)` = the particles whose sphere of radius `R/2` meets the boundary of `f(C)`, the *outer surface*. `D_j` = those whose sphere meets the boundary of `H_j`.
- `Z(A)` = the partition function of all `X` with `b(X)` in `A`. `P(μ)` = the pressure in infinite volume.
- For `ρ > 0` let `Z^ρ(Q)` be the same sum over `N ≥ ρ|Q|` only, and `P_ρ(μ) = sup over cubes Q of |Q|^(-1) log Z^ρ(Q)`, the pressure of dense cubes. `ρ` is such that `Z^ρ(Q) > 0` for some `Q`.

## Statement

Let `η, p₀, ρ > 0`. There is a number `c₁`, depending only on `η, p₀, R, r₀`, with the following property. Let `P_ρ(μ₀) = 0` and `P_ρ(μ₁) = p₀`. Suppose that for all `μ` in `[μ₀, μ₁]`, with `p = P_ρ(μ)`, and all `m ≥ 1`:

**(S)** the integral over all pieces `C` with `|D(C)| = m`, up to shifts and divided by `N(C)!`, of

    exp( μN(C) - E(C) - p|f(C)| ) · Π_j min( Z(H_j), exp(p|H_j| + |D_j|) )

is at most `exp(-c₁m)`.

**Then there is `μ*` in `[μ₀, μ₁)` with `P(μ*) = P_ρ(μ*)`, such that `P' ≤ η` everywhere to the left of `μ*` and `P' ≥ ρ` everywhere to the right** (`P'` = left or right derivative).

If `η < ρ`, this is a jump of the density, and `μ*` is unique.

(S) with any smaller number in `[0, P_ρ(μ)]` in the place of `p` implies (S).

**Not claimed.** That (S) holds for a given force; for one built force it follows from `defects-in-a-spring-crystal-summed-at-every-length` and the proof of `the-density-of-a-crystal-of-springs-jumps`. Any order in the dense state.
