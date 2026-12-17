---
rg: 2
id: random-colourings-mix-fast-with-two-spare-colours
kind: claim
root: true
title: "Open: random recolouring of a graph of maximal degree Δ mixes in time of order n log n as soon as there are Δ + 2 colours (Levin, Peres and Wilmer, Question 7)"
---

**OPEN.** Not proved and not refuted in anything we found. This page fixes the statement and records what is known on 16 December 2026.

**In plain words.** Colour the vertices of a graph so that neighbours differ. Again and again pick a random vertex and give it a random colour that none of its neighbours has. How many colours are needed before this simple procedure forgets its start as fast as it possibly could? If every vertex has at most `Δ` neighbours, two colours more than `Δ` should be enough.

**Asked in** D. Levin, Y. Peres and E. Wilmer, *Markov Chains and Mixing Times*, second edition (2017), Chapter 26, Question 7, https://pages.uoregon.edu/dlevin/MARKOV/. The book names no person for the question. It writes "bigger than `Δ + 2`"; the usual form of the conjecture, credited to Jerrum in the paper of Yang below, has `q >= Δ + 2` and asks for polynomial mixing. The book asks for more: the order `n log n`.

## The statement

`G` is a graph with `n` vertices and maximal degree at most `Δ`. One step of Glauber dynamics picks a uniform vertex and gives it a uniform colour among the colours absent from its neighbours.

**Claim.** For every `Δ` there is a constant `C(Δ)` so that for every such `G` and every `q >= Δ + 2` the mixing time is at most `C(Δ) n log n`.

A stronger form asks for one constant `C` for all `Δ`. A counterexample to the claim is a sequence of graphs of bounded degree for which the mixing time is not `O(n log n)`.

## What is known for all graphs

| Colours | Speed | Source |
|---|---|---|
| `q > 2Δ` | rapid | Jerrum; Salas and Sokal |
| `q > (11/6)Δ` | polynomial | Vigoda |
| `q >= (11/6 - ε_0)Δ`, `ε_0` tiny | see the paper | Chen, Delcourt, Moitra, Perarnau and Postle, [arXiv 1810.12980](https://arxiv.org/abs/1810.12980) |
| `q >= 1.809Δ`, `Δ >= 125` | `n log n` for flip dynamics, and for Glauber dynamics at fixed `Δ` | Carlson and Vigoda, [arXiv 2407.04870](https://arxiv.org/abs/2407.04870) |
| `q >= 1.7408Δ`, `Δ` large | spectral gap of order `1/n` | Li and Oveis Gharan, 2026, as cited by Yang; we did not find the paper itself |
| `q >= (1 + 1/e + γ)Δ`, `Δ >= Δ_0(γ)` | spectral gap at least `κ_γ / n`; mixing time `O_γ(n^2 log q)`; `O(n log n)` when `Δ` and `q` are bounded | X. Yang, 3 November 2026, [arXiv 2611.04699](https://arxiv.org/abs/2611.04699) |

So the best factor we found is `1 + 1/e = 1.3679` for large `Δ`, no longer a little below `11/6`. Yang's paper is a preprint, version 1; we have not checked its proof and know of no review.

## What is known for special graphs

These lines are taken from Yang's introduction, except the one on trees.

- **No triangles:** gap of order `1/n` for `q >= (α_0 + ε)Δ`, `α_0 = 1.763...` (Chen and Feng).
- **Girth at least 5, `Δ` large:** gap of order `1/n` for `q >= (1 + δ)Δ` (Chen and Liu).
- **Girth at least 7, `Δ` large:** `O(n log n)` for `q >= (1 + δ)Δ`, for the Metropolis version (Jain, Mizgerd and Vigoda).
- **Girth large in terms of `Δ`:** `O_Δ(n log n)` for `q >= Δ + 3` (Chen, Liu, Mani and Moitra). This is one colour short of the claim.
- **Line graphs:** `q >= Δ + 5` (Haqi).
- **Regular trees:** `O(n log n)` for `q >= Δ + 2` with any boundary condition (Martinelli, Sinclair and Weitz, [DOI 10.1002/rsa.20132](https://doi.org/10.1002/rsa.20132)), as reported in [arXiv 1412.3156](https://arxiv.org/abs/1412.3156) for `d`-ary trees and `d + 3` colours, where `Δ = d + 1`.

## Where the best method stops

Yang fixes one colour and looks at the set of vertices that have it. Given suitable information about the other colours, this set is a random independent set, a hard-core model, with activity at most `1/(q - Δ - 1)`. The proof needs a spectral gap for that model on every graph of maximal degree `Δ`, uniformly. Such a gap is known below the uniqueness threshold of the `Δ`-regular tree, which is about `e/Δ`. The condition `1/(q - Δ - 1) < e/Δ` is `q > (1 + 1/e)Δ + 1`, and this is where the number comes from.

That this step is what blocks the method is our reading; the parts of the paper we read do not say so.

## Attempts

None of ours yet.

## How this page was made

The question was read in the book. Yang's paper was read in its HTML version through a reading helper: abstract, Sections 1 and 2 and parts of the proof; Sections 7.3 to 7.5 and the list of references were not read. The other papers were seen in search results or through Yang's text. The search covered the web, the titles of OpenAI's preprints of 16 December 2026 and this graph. It found no proof and no counterexample for `q >= Δ + 2`, and nothing below `1 + 1/e` for all graphs. A very recent preprint may be missing.
