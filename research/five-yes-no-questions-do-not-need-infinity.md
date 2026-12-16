---
rg: 2
id: five-yes-no-questions-do-not-need-infinity
kind: claim
root: true
title: With five yes/no questions infinite entanglement is never better than finite entanglement
artifacts: [notes/small-quantum-games/hilbert-series.c, notes/new-branches/small-quantum-games.md]
distinct_from:
  four-yes-no-questions-do-not-need-infinity: that is the case of four questions, proved by Gao, Yu and Zhi.
  infinity-needs-5-to-8-yes-no-questions: that gives the bounds 5 and 8 for the smallest number; this would raise the 5 to 6.
---

**In plain words.** Two players in separate rooms are asked yes/no questions and may share entangled particles. If there are only five different questions, can infinitely much entanglement ever beat every finite amount by a clear margin?

**What an answer makes possible.** It would narrow down where infinity begins to matter, which is known to be at 5, 6, 7 or 8 questions (`infinity-needs-5-to-8-yes-no-questions`): a yes means that the number is 5, a no means that it is at least 6.

**Sub-questions.** `pair-laws-of-three-symmetries-have-matrix-models`, `yes-no-game-with-few-questions-and-visible-gap`.

**Open.** We do not know which answer to expect. The question is stated as open by M. Gao, T. Yu and L. Zhi, arXiv:2612.09484, in the introduction after Theorem 1.1; see also Section 5.

## Statement

For all real numbers `b_1, ..., b_5` and `r_ij` (`1 ≤ i < j ≤ 5`), all symmetries `X_1, ..., X_5` in a von Neumann algebra with a faithful normal tracial state `τ`, and all `ε > 0` there are a size `d` and symmetries `X'_1, ..., X'_5` in `M_d` with

    Σ b_i tr(X'_i) + Σ r_ij tr(X'_iX'_j)  ≥  Σ b_i τ(X_i) + Σ r_ij τ(X_iX_j) - ε.

In the words of `yes-no-games-tame-graphs-are-minor-closed`: the complete graph `K_5` is tame.

## What is left

- If the graph of the nonzero couplings has none of the gem, the domino and `K_4` with one subdivided edge as a minor, the statement is true (`yes-no-games-tame-without-gem-domino-split-k4`). So a five-question game that is still open contains the gem or `K_4` with one subdivided edge.
- If the couplings come from a tree, the statement is true (`tree-coupled-yes-no-games-do-not-need-infinity`). If all `b_i` are 0, it is true (Tsirelson).

## Attempts

- *Growth of the algebra, with random coefficients.* For four questions Gao, Yu and Zhi use that a best strategy satisfies `[P_i, Σ_j c_ijP_j] = 0`, and that the algebra with generators `x_i` and relations `x_i^2 = 0`, `[x_i, Σ_j c_ijx_j] = 0` has dimension at most `(k+1)^2` in degree `k` if all `c_ij` are equal and nonzero, hence also for generic ones. For five generators equal coefficients give exponential growth. The comparison would work with any other special coefficients too, so we computed the dimensions for random `c_ij` modulo the prime 2147483629 (`notes/small-quantum-games/hilbert-series.c`). For `K_5`, and also for the gem, for `K_4` with one subdivided edge and for the 5-cycle (other `c_ij = 0`) they are `1, 5, 16, 45, 121, 320` in degrees 0 to 5. These are the Lucas numbers `L_{2k+2}` minus 2, so they suggest exponential growth at a rate of about 2.618. For `K_4` they are `(k+1)^2` up to degree 14. So these relations alone do not seem to settle five questions. This is no evidence for a separation: the 5-cycle has the same numbers and is tame.
- *What the relations leave out.* A best strategy also satisfies `X_i(b_i + Σ_j r_ijX_j) ≥ 0`, and it comes with a trace. The proof for cycles (`yes-no-games-on-cycles-do-not-need-infinity`) uses the trace. The inequality is what removes a question with only two neighbours, as in part 2 of `yes-no-games-tame-graphs-are-minor-closed`; we have not found a way to use it for five questions.
