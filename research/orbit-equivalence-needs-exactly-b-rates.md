---
rg: 2
id: orbit-equivalence-needs-exactly-b-rates
kind: claim
title: "How many rates does Dye's theorem need? For every infinite finitely generated amenable group exactly as many as the least size of an unbounded family of functions"
distinct_from:
  uniqueness-theorems-without-a-rate: "There the number is found for hierarchies and filtrations, and for actions of a group only the bounds 𝔟 and 𝔡 are given. Here it is found for actions and integrable cocycles."
---

**Status, 2026-12-16.** Proved in `orbit-equivalence-needs-exactly-b-rates-proof`. Written by an AI agent and read by another one, who found it correct. No human expert has checked it. It uses Theorem C of `uniqueness-theorems-without-a-rate`, and for the lower bound the theorem for actions of `no-rate-for-nested-finite-equivalence-relations`.

**In one sentence.** No single rate serves all pairs of actions of an amenable group; the number of rates that are needed is exactly `𝔟`.

## Statement

Let `Γ` be an infinite amenable group with a finite symmetric generating set `Σ`. Orbit equivalences, the cocycles `α, β` and `φ`-integrability (of both cocycles) are as in `no-quantitative-ornstein-weiss-theorem`. A family of functions `ℕ -> ℕ` is unbounded if no single function is eventually at least as large as each of them; `𝔟` is the least size of an unbounded family. So `ℵ_1 <= 𝔟 <= 2^(ℵ_0)`, and the usual axioms do not decide which cardinal it is.

**Theorem.** *Let `κ_Γ` be the least number of nondecreasing unbounded functions `φ` such that any two free ergodic actions of `Γ` are `φ`-integrably orbit equivalent for one of them. Then `κ_Γ = 𝔟`.*

*There are functions `φ_α`, `α < 𝔟`, such that for any two free ergodic actions some `φ_α` and some orbit equivalence satisfy, for all `s` in `Σ`,*

    ∫ φ_α(|α(s, x)|) dμ <= 2      and      ∫ φ_α(|β(s, x)|) dμ <= 2.

**What this says.** `κ_Γ` does not depend on `Γ`. A rate need not be slow at all scales in order to serve a given pair; it is enough that it stands still for a long time again and again. This is why the number is `𝔟` and not the least size of a dominating family.

## The tool

**Lemma 1 (uniform dyadic tilings).** *There are functions `ε(n) -> 0` and `r(n)` that depend only on `Γ` and `Σ`, such that the orbit relation of every free action `T` of `Γ` that preserves a probability measure is the union of a dyadic hierarchy `𝓕` with, for all `n` and all `s` in `Σ`,*

    μ{ x : T_s x is not in [x]_(F_n) } <= ε(n)      and      μ{ x : [x]_(F_n) is not contained in B(r(n)) x } <= ε(n).

All classes of `F_n` have exactly `2^n` points. So all free actions of `Γ` are hyperfinite in the same way and at the same speed; they differ only in how the pieces of different sizes are coloured.

## What is not claimed

- Only one group at a time is treated. The functions `φ_α` depend on `Γ`.
- Nothing is said if only one of the cocycles has to be integrable.
- One web search on 16 December 2026 for this question; see `uniqueness-theorems-without-a-rate` for the others.
