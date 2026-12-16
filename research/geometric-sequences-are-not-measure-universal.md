---
rg: 2
id: geometric-sequences-are-not-measure-universal
kind: claim
title: "For every ratio q there is a compact set of almost full measure without an affine copy of the sequence q, q^2, q^3, ... (OpenAI)"
---

**ESTABLISHED (literature import)** by `geometric-sequences-are-not-measure-universal-citation`. The result is OpenAI's, not ours.

**Theorem.** For all `q` and `h` in `(0,1)` there is a compact set `E` in `[0,1]` of Lebesgue measure greater than `1 - h` such that for every real `x` and every real `s` different from 0 some number `x + s q^n`, `n >= 1`, is not in `E`.

This is the case of geometric sequences of the similarity conjecture of P. Erdos: for no infinite set `A` of real numbers does every set of positive measure contain a copy `x + sA` with `s` not 0.

**What it gives us.**

- The conjecture also holds for every set `A` that contains, for some real `y`, some `t` not 0 and some `q` in `(0,1)`, all the numbers `y + t q^n` with `n >= 1`: a copy of `A` in `E` would contain a copy of the geometric sequence.

**What it does not say.** The conjecture for all infinite sets is not proved. The set `E` may depend on `q`.

Source: OpenAI, *The geometric case of the Erdos similarity conjecture*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026
