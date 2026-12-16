---
rg: 2
id: pixton-completeness-fails-in-chow-and-cohomology
kind: claim
title: For g = 10^60 and n = 3 binom(g,3) some tautological relation in the rational Chow ring of the moduli space of stable n-pointed curves of genus g is not in the span of Pixton's relations (OpenAI)
---

**ESTABLISHED (literature import)** by `pixton-completeness-fails-in-chow-and-cohomology-citation`. The result is OpenAI's, not ours.

Let `M(g,n)` be the moduli space of stable curves of genus `g` with `n` marked points, and let `S(g,n)` be its strata algebra, the rational algebra of formal decorated stable graphs. The map `q` from `S(g,n)` to the rational Chow ring of `M(g,n)` sends a graph to the
pushforward of its decoration; the image is the tautological ring. Let `P(g,n)` be the span of Pixton's relations of 2012, after gluing them into larger graphs with arbitrary classes at the other vertices. It was known that `P(g,n)` lies in the kernel of
`q`, and Pixton conjectured that it is the whole kernel.

**Theorem.** Let `g = 10^60`, `D = g(g-1)(g-2)/6` and `n = 3D`. The paper defines explicitly a class `Y` of degree `2D` in `S(g,n)` with `q(Y) = 0` that is not in `P(g,n)`.

**Corollary.** The image of `Y` in the rational cohomology group of `M(g,n)` of degree `4D` is zero too. So Pixton's relations do not give all relations in rational cohomology either.

**What it does not say.** The numbers `g` and `n` are not claimed to be the smallest. The example is on the full space of stable curves; nothing is claimed for the open space of smooth curves or for curves of compact type. The question whether the tautological ring is Gorenstein is a
different one.

Source: OpenAI, *A high-arity counterexample to Pixton completeness in Chow*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/A-high-arity-counterexample-to-Pixton-completeness-in-Chow-September-24-2026
