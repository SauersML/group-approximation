---
rg: 2
id: symmetric-polar-products-have-gromov-width-four
kind: claim
title: For n at least two and every origin-symmetric convex body K in R^n the product of the interiors of K and of its polar body has Gromov width 4 (OpenAI)
distinct_from:
  op-mahler-symmetric: that is the inequality for the volumes together with its cases of equality; this is about embedded balls and implies the inequality for n at least two.
---

**ESTABLISHED (literature import)** by `symmetric-polar-products-have-gromov-width-four-citation`. The result is OpenAI's, not ours.

Let `K` be a compact convex set in `R^n` with nonempty interior and `K = -K`, and let `K°` be its polar body, the set of all `p` with `<q, p> <= 1` for all `q` in `K`. Let `U_K` be the product of the interiors of `K` (positions) and `K°` (momenta) in `R^(2n)`
with the standard symplectic form. An open ball of radius `r` has capacity `pi r^2`. The *Gromov width* of `U_K` is the supremum of the capacities of balls that embed symplectically into it.

**Theorem.** Let `n >= 2`. Then the Gromov width of `U_K` is 4 for every such `K`, and a ball of every capacity below 4 embeds.

**What it gives us.**

- *The symmetric Mahler inequality* (one line, for `n >= 2`): a ball of capacity `c` has volume `c^n/n!`, and symplectic embeddings preserve volume, so letting `c` tend to 4 gives `|K| |K°| >= 4^n/n!`. This is the inequality on the page `op-mahler-symmetric`,
  by another proof.
- *Several balls* (one line, for `n >= 3`): closed balls of capacities `R_i` with `R_1^n + ... + R_k^n < 4^n` and `R_i + R_j < 4` for all pairs embed disjointly into `U_K`, because by `symplectic-balls-pack-by-volume-and-pairs` they embed into an open ball of
  some capacity `c < 4`, and that ball embeds into `U_K`.

**What it does not say.** It is not claimed that a ball of capacity exactly 4 embeds. Bodies that are not symmetric about the origin are not treated, and the theorem does not say when equality holds in the inequality for the volumes.

Source: OpenAI, *Symplectic Balls in Symmetric Polar Products*, 22 September 2026, https://github.com/openai/math/tree/main/preprints/Symplectic-Balls-in-Symmetric-Polar-Products-September-22-2026
