---
rg: 2
id: finite-subsets-of-lp-embed-in-low-dimension
kind: claim
title: "For fixed 1 < p < infinity and D > 1 every n-point subset of L_p embeds in l_p^d with distortion at most D for some d = n^o(1) (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Subpolynomial dimension reduction in Lp*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Subpolynomial-dimension-reduction-in-Lp-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `1 < p < ∞`, `p ≠ 2`, and put `γ = 2 - p` for `p < 2` and `γ = 1 - 2/p` for `p > 2`. For every `D > 1` there is a constant `C` such that for `n >= 2` every set of `n` points in a real `L_p` space embeds with distortion at most `D` into `ℓ_p^d` for some `d <= exp(C (log n)^γ)`. Here `γ < 1`, so `d` grows more slowly than every
power of `n`. For some sets of `n` points at least `log n / log(1 + 2D)` dimensions are needed. For isometric embeddings, `D = 1`, the least dimension that serves all sets of `n` points is at least `⌊(n-1)/4⌋^2` for `n >= 9`, and at most `n(n-1)/2`.

**The question it answers.** Dimension reduction in `L_p` with the same exponent `p`. For `p = 2` the lemma of Johnson and Lindenstrauss gives a multiple of `log n`. For `1 < p < 2` bounds of about `n` were known (Schechtman).

**What it gives us.** For groups: let `B` be the ball of radius `r >= 1` in a finitely generated group with a word metric, and suppose that it embeds in `L_p` with distortion `D_0`. The number of points of `B` is at most `exp(c r)`. So `B` also embeds into `ℓ_p^d` with distortion `2 D_0` and `d <= exp(C' r^γ)`, where `C'` depends on `p` and on `c` only.  Proof: take such an embedding and
compose it with the one from the theorem for the image of `B`, with `D = 2`.

**What it leaves open.** The true order of the dimension. For `p > 2` a multiple of `log n` is not enough (Naor and Ren). The case `p = 1` is left out; there Brinkman and Charikar found an obstruction that holds also for maps that are not linear.
