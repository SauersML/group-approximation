---
rg: 2
id: symplectic-balls-pack-by-volume-and-pairs
kind: claim
title: For n at least three finitely many closed symplectic 2n-balls of capacities R_i embed disjointly into an open 2n-ball of capacity R exactly if the sum of the R_i^n is less than R^n and R_i + R_j < R for every pair (OpenAI)
---

**ESTABLISHED (literature import)** by `symplectic-balls-pack-by-volume-and-pairs-citation`. The result is OpenAI's, not ours.

Let `B(R)` be the closed ball of all `z` in `C^n` with `pi |z|^2 <= R`, with the standard symplectic form. An embedding of closed balls means a symplectic embedding of a neighbourhood of them.

**Theorem.** Let `n >= 3` and `k >= 1` be integers and `R, R_1, ..., R_k` positive real numbers. The disjoint union of `B(R_1), ..., B(R_k)` embeds symplectically into the interior of `B(R)` if and only if
`R_1^n + ... + R_k^n < R^n` and `R_i + R_j < R` for all `i < j`.

**What it gives us.**

- *Many equal balls fill almost everything* (one line): for `k >= 2^n` equal balls of capacity `r` in a ball of capacity 1 the condition `k r^n < 1` gives `r < 1/2`, so volume is the only obstruction.

**What it does not say.** In real dimension four, `n = 2`, there are further obstructions, and the two conditions do not suffice. The theorem is about a ball as the target.

Source: OpenAI, *Symplectic Ball Packings in Higher Dimensions*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Symplectic-Ball-Packings-in-Higher-Dimensions-September-23-2026
