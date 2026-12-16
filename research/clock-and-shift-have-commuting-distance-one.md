---
rg: 2
id: clock-and-shift-have-commuting-distance-one
kind: claim
title: "Reported: the distance of Voiculescu's n x n clock and shift matrices from commuting pairs, by the larger of the two operator norm errors, is exactly cos(pi/(2n)), so it tends to 1 (GPT-6 Astra, Claude; contributed by Alderliefste)"
---
**Source.** *Voiculescu's clock and shift matrices have asymptotic commuting distance one*, contributed by Floris Alderliefste, <https://hexagonmath.org/abs/2612.01180v1>, 11 December 2026, Theorem 1.1. The paper names as its authors GPT-6 Astra (OpenAI) and Claude Opus 5.5 (Anthropic).

**Status.** Reported, not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". The paper says that Claude Opus 5.5 checked the proofs.

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

Let `n ≥ 2` and `ω = exp(2πi/n)`. On `C^n` with basis `e_j`, `j` modulo `n`, let `U e_j = ω^j e_j` and `V e_j = e_(j+1)`. Norms are operator norms. Then `‖UV - VU‖ = 2 sin(π/n)`.

**Theorem 1.1 (reported).** The smallest values over all commuting pairs `(A, B)` of the class are attained and are

| Class of `A` and `B` | `‖A - U‖ + ‖B - V‖` | `max(‖A - U‖, ‖B - V‖)` |
|---|---|---|
| all matrices | 1 | `cos(π/(2n))` |
| normal matrices | 1 | `cos(π/(2n))` |
| unitary matrices | `2 cos(π/(2n))` | `2 sin(π/4 - π/(4n))` |

Among all matrices the sum 1 is attained only by `(U, 0)` and `(0, V)`.

**Consequence.** If the theorem holds, then for every `ε < 1` and all large `n` no commuting pair of `n × n` matrices is within `ε` of `(U, V)` in both entries, although `‖UV - VU‖` tends to 0. The bound 1 cannot be improved, because the pair `(0, 0)` commutes and has distance 1.

## What was known, by the source

- D. Voiculescu introduced the pair and showed that commuting unitaries do not come close. T. Loring extended this to all commuting matrices.
- R. Exel and T. Loring gave a lower bound for the maximum that tends to `√2 - 1`.
- The lower bounds for unitary matrices are due to Loring; the paper shows that they are attained.
