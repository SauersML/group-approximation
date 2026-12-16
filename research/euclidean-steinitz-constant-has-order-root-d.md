---
rg: 2
id: euclidean-steinitz-constant-has-order-root-d
kind: claim
title: "Vectors of length at most one in R^d with sum zero can be ordered so that every partial sum has length at most C sqrt(d) (OpenAI)"
---
**ESTABLISHED (literature import)** by `euclidean-steinitz-constant-order-root-d-via-openai`. The theorem is due to
OpenAI, [*The Euclidean Steinitz–Bergström theorem*](https://github.com/openai/math/tree/main/preprints/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026), 24 September 2026.

**In plain words.** Someone makes many steps, each of length at most one, and at the end is back at the start. If the order of the steps is free, how far from home must one go on the way? Not farther than a fixed multiple of the square root of the dimension, no matter how many steps there are.

**Statement.** There is a constant `C` such that for all `d, N >= 1` and all vectors `v_1, ..., v_N` in `R^d` of Euclidean length at most one:
1. There are signs `s_1, ..., s_N` such that each of the sums `s_1 v_1 + ... + s_k v_k`, for `k = 1, ..., N`, has length at most `C sqrt(d)`.
2. If `v_1 + ... + v_N = 0`, then the vectors have an order in which each partial sum has length at most `C sqrt(d)`.

The order `sqrt(d)` in part 2 is best possible: the smallest bound that always works is at least `sqrt(d)/2`.

**History, as told in the paper.** The rearrangement theorem goes back to Steinitz. Grinberg and Sevast'yanov proved the bound `d` for every norm. The conjecture `C sqrt(d)` for the Euclidean norm is attributed to Bergstroem; the question of part 1 is stated by Bansal, Jiang, Meka, Singla and Sinha. Banaszczyk proved part 1 with `sqrt(d) + sqrt(log N)`, and a preprint of Dutta, Jha and Jiang of April 2026 states `sqrt(d) + d^(1/4) (log N)^(7/4)` for both parts, up to constants, with an efficient method. That
part 1 gives part 2 is an argument of Chobanyan. One of the two main steps of the new proof adapts a method of Guo, Fang and Lu (preprint of September 2026), who credit an AI research agent for their proof.

**What it gives us.** No page here depends on it yet.

**Not said.** The proof does not give a fast way to find the signs or the order. No value for `C` is stated in the theorem.
