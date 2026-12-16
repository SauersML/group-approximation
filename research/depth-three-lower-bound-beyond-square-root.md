---
rg: 2
id: depth-three-lower-bound-beyond-square-root
kind: claim
title: "One language in P needs OR-AND-OR circuits with more than 2^(A sqrt n) gates for every A and all n >= N(A) (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Beyond the Square-Root Exponent for Depth-Three Boolean Circuits*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beyond-the-Square-Root-Exponent-for-Depth-Three-Boolean-Circuits-September-23-2026/main.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For a Boolean function `f` let `S_3(f)` be the least number of gates of a circuit that computes `f` as an OR of ANDs of ORs of literals, with any number of inputs at each gate; all gates count. There is a language `L`, decided in polynomial time, such that `log_2 S_3(f_n) / √n` tends to infinity, where `f_n` is the membership function of `L` on words of length `n`.

**The question it answers.** Whether one function in P goes beyond `2^{A√n}` for every constant `A`. Bounds `2^{c√n}` for explicit functions were known from Håstad on; for parity this order is exact (Paturi, Pudlák and Zane), so parity cannot serve here.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** A bound `2^{n^{1/2+ε}}` with a fixed `ε > 0`: the paper says that its theorem is weaker than that.
