---
rg: 2
id: orbit-equivalence-needs-exactly-b-rates
kind: claim
title: "How many rates does Dye's theorem need? For every infinite finitely generated amenable group exactly as many as the least size of an unbounded family of functions"
distinct_from:
  uniqueness-theorems-without-a-rate: "There the number is found for hierarchies and filtrations, and for actions of a group only the bounds 𝔟 and 𝔡 are given. Here it is found for actions and integrable cocycles."
---

**Status, 2026-12-17.** Proved in `orbit-equivalence-needs-exactly-b-rates-proof`. Written by an AI agent and read by two others, who found it correct. No human expert has checked it. It uses Theorem C of `uniqueness-theorems-without-a-rate`, and for the lower bound the theorem for actions of `no-rate-for-nested-finite-equivalence-relations`.

**In one sentence.** No single rate serves all pairs of actions of an amenable group; the number of rates that are needed is exactly `𝔟`.

## Statement

Let `Γ` be an infinite amenable group with a finite symmetric generating set `Σ`. Orbit equivalences, the cocycles `α, β` and `φ`-integrability (of both cocycles) are as in `no-quantitative-ornstein-weiss-theorem`. We give `φ` on the integers `t >= 0` only; on `[0, ∞)` let `φ(t) = φ(⌊t⌋)`. A family of functions `ℕ -> ℕ` is unbounded if no single function is eventually at least as large as each of them; `𝔟` is the least size of an unbounded family. So `ℵ_1 <= 𝔟 <= 2^(ℵ_0)`, and the usual axioms do not decide which cardinal it is.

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
- The uniform bounds in Lemma 1 are not presented as new, see the next section.

## What was known

- *The question.* T. Delabie, J. Koivisto, F. Le Maître and R. Tessera ask whether one unbounded increasing function `φ` serves all pairs of free ergodic actions of `Γ` ([arXiv:2002.00719](https://arxiv.org/abs/2002.00719), Question 1.5; 1.12 in the journal, Ann. H. Lebesgue 5 (2022)). They show that every pair has some `φ`. That one `φ` is not enough is the theorem for actions in `no-rate-for-nested-finite-equivalence-relations`; here the question is how many are.
- *Filtrations.* That no single sequence serves all dyadic filtrations is due to A. M. Vershik (1973, 1994), see `uniqueness-theorems-without-a-rate`, Section 5.
- *Orbit equivalence.* The nearest statement in print is Proposition 4.2.1 of A. M. Vershik, *Four definitions of the scale of an automorphism*, Funct. Anal. Appl. 7 (1973), 169-181, stated without proof. For every ergodic `T` and all `r_1, r_2, ...`, with `q_n = r_1 ... r_n`, there is an ergodic `S` such that no conjugate of `S` has the form `x -> T^(t(x)) x` with `μ(|t| > q_n) = o(1/q_n)`. This is a condition on one cocycle only. If `φ(|t|)` is integrable, then `μ(|t| > q) = o(1/φ(q))`. So this excludes a function `φ` only if it is at least `const · q_n` at the places `q_n`, and says nothing about slower ones.
- *Tilings.* The bounds that all free actions have in common come from D. S. Ornstein and B. Weiss, *Entropy and isomorphism theorems for actions of amenable groups* (1987). Related: exact tilings, with shapes that depend on the action (Conley, Jackson, Kerr, Marks, Seward and Tucker-Drob, [arXiv:1704.00699](https://arxiv.org/abs/1704.00699), Theorem 3.6), and one random nested sequence for all measures (Elek and Timár, [arXiv:2408.12565](https://arxiv.org/abs/2408.12565), Theorem 4). Classes of exactly `2^n` points with common bounds we did not find.
- *The number.* We found no earlier source for the number of rates, nor for the statement that countably many do not suffice. Near it: filtrations for which the good subsequences are known exactly (Ceillier, [arXiv:1101.1930](https://arxiv.org/abs/1101.1930); Ceillier and Leuridan, [arXiv:1208.0110](https://arxiv.org/abs/1208.0110)); Borel boundedness, where `𝔟` meets hyperfinite relations (Boykin and Jackson 2007; Coskey and Schneider, [arXiv:1103.2312](https://arxiv.org/abs/1103.2312)); `𝔟` and `𝔡` as weights of coarse structures (Banakh, [arXiv:2002.08800](https://arxiv.org/abs/2002.08800)).
- Searched on 17 December 2026: the web, arXiv, DataCite, GitHub, and by title the papers that cite arXiv:2002.00719 or arXiv:2201.06662. Not searched: MathSciNet, zbMATH, Zenodo, MathOverflow.
