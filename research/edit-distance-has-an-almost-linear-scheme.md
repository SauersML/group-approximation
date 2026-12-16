---
rg: 2
id: edit-distance-has-an-almost-linear-scheme
kind: claim
title: "For every fixed rational eps in (0,1), the edit distance of two strings of total length N can be approximated within the factor 1 + eps in expected time N^(1 + o(1)) (OpenAI)"
distinct_from:
  edit-distance-distortion-in-l1: "that page is about one map of all strings into l^1 and its distortion; this one is about computing the distance of two given strings"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*An Almost-Linear Approximation Scheme for Edit Distance*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-Almost-Linear-Approximation-Scheme-for-Edit-Distance-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** The edit distance of two strings is the least number of insertions, deletions and substitutions of one symbol that change one into the other. There is one randomized algorithm that takes two strings of total length `N`, over an alphabet of integers bounded by a polynomial in `N`, and a rational `ε` in `(0, 1)`, and returns an integer that with probability at least `2/3` lies between the distance and `1 + ε` times the distance. For every fixed `ε` its expected running time, for the worst input, is `N^{1 + o(1)}`. For equal strings it always returns 0.

**The question it answers.** Whether the approximation can be both as good and as fast as one likes. Before, for every fixed `ξ > 0`, time `O(n^{1 + ξ})` was known with a constant factor that depends on `ξ` (Andoni and Nosatzki), and a factor `1 + ε` in time `n^2 / 2^{log^{Ω(1)} n}` (Mao and Rubinstein). An exact algorithm without random choices in time `n^{2 - δ}` would contradict the strong exponential time hypothesis (Backurs and Indyk).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** How the time depends on `ε`: the paper says that it does not assert a polynomial dependence on `1/ε`. The algorithm returns the number only, not a list of edits.
