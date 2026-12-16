---
rg: 2
id: doubling-hilbert-subset-without-euclidean-embedding
kind: claim
title: "Some doubling subset of Hilbert space has no bi-Lipschitz embedding into any finite-dimensional space (OpenAI)"
---
**ESTABLISHED (literature import)** by `doubling-hilbert-subset-without-embedding-via-openai`. The theorem is due to
OpenAI, [*A doubling Hilbert subset with no finite-dimensional bi-Lipschitz embedding*](https://github.com/openai/math/tree/main/preprints/A-doubling-Hilbert-subset-with-no-finite-dimensional-bi-Lipschitz-embedding-September-25-2026), 25 September 2026.

**In plain words.** A set is doubling if every ball in it is covered by a fixed number of balls of half the size; so it looks
finite-dimensional at every scale. Even if such a set lies in Hilbert space, one cannot always press it into a finite-dimensional
space without spoiling distances by more and more.

**Statement.**
1. There is a subset `S` of the real Hilbert space `l_2`, with doubling constant at most `76800`, that has no bi-Lipschitz embedding
   into `R^k` for any `k`.
2. There is a universal constant such that every infinite-dimensional real Banach space contains a compact subset, with doubling
   constant at most this constant, that has no bi-Lipschitz embedding into any finite-dimensional real normed space.

**History, as told in the paper.** The question is due to Lang and Plaut, and independently to Gupta, Krauthgamer and Lee. For subsets
of `L_p` with `p > 2` such examples were known (Lafforgue and Naor; Bartal, Gottlieb and Neiman; Baudier, Swiecicki and Swift).
Schioppa had announced a negative answer for Hilbert space and withdrew it. The set `S` also lies isometrically in `L_p[0, 1]` for
every finite `p >= 1` (Corollary 5 there), which answers a question of Lafforgue and Naor for `1 < p < 2`.

**What it gives us.** It marks the limit of `doubling-snowflakes-embed-bilipschitz-in-rn`: for the metric `d^(1 - epsilon)` with
`0 < epsilon < 1` a doubling space embeds in some `R^N` (Assouad), but for `epsilon = 0` this fails even for subsets of Hilbert space.
That it fails for some doubling spaces was known before. The standard example is the Heisenberg group with its Carnot metric
(Semmes, from a theorem of Pansu; not from this paper). That space does not embed in Hilbert space either, so it left the question open.
