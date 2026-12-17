---
rg: 2
id: non-mf-via-powers-that-return
kind: route
title: "Dead. Some power of a finite matrix is nearly 1, so let a group make an element conjugate to all its powers at one price"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - spectral-recurrence-power-return-non-mf-criterion
  - uniform-power-return-self-hash
---

**This road is closed.** The obstacle is a theorem: `powers-never-return-at-one-price`.

**The idea.** A unitary matrix of size `n` has a power close to 1. If a word `w` is conjugate to all its powers `w^m`, and matrices respect this at one price for all `m`, then `w` itself is close to 1 in every model.

**How far it got.** The implication is correct (`spectral-recurrence-power-return-non-mf-criterion`). Missing was a group with the one price. It was known that a bounded number of relators can't pay for it (`power-return-certificates-have-linear-area`).

**Where it dies.** At the one price, for every group and every word, from whatever source the price comes. Take unitary `2 × 2` matrices close to 1 for the generators. All relators are close to 1, and so is `w` with all its conjugates. But `w` turns by a small angle that is not 0, and one can choose the matrices such that this angle is exactly `π/m`. Then `w^m = -1`.

**Two repairs that don't work.**
- *A price that grows slowly.* It must grow at least like a fixed positive power of `m`.
- *The inequality only for models in which `w` is far from 1.* Put the small `2 × 2` block beside such a model. The sum is again such a model, and it breaks the inequality. So the restricted inequality holds only if there are no such models with a small error, which is what one wants to prove.

**What is not closed.** Words such as `[v^k a v^-k, b]`, in which the powers of `v` cancel when `a` and `b` are 1. See `non-mf-via-a-clock-that-never-repeats`.
