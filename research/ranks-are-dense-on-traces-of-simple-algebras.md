---
rg: 2
id: ranks-are-dense-on-traces-of-simple-algebras
kind: claim
title: "In every unital simple non-elementary C*-algebra the ranks of positive elements are uniformly dense in the positive continuous affine functions on the traces"
---

**ESTABLISHED (2026-12-16)** by `ranks-dense-on-traces-via-thiel`.

Let `A` be a unital simple C\*-algebra that is not a matrix algebra and has a tracial state. Let `f` be a continuous affine
function on the tracial states with `f > 0`, and let `ε > 0`. Then there are `m` and a positive `e` in `M_m(A)` such that

```text
|f(τ) − d_τ(e)| ≤ ε     for all tracial states τ,     d_τ(e) = lim_n τ(e^(1/n)).
```

Nothing else is assumed: no separability, no exactness, no stable rank one, no condition on the extreme traces.

**What it gives.**

- All ranks almost occur in every simple ASH algebra: `stw99-problem-xxiv-ash-ranks-almost-occur`.
- Strict comparison by traces implies pureness for every unital simple non-elementary C\*-algebra (Corollary B of the
  paper). For exact algebras this is part (1) of `stw99-problem-xxvii-comparison-vs-divisibility`.

**What it does not give.** The function `τ → d_τ(e)` need not be continuous, and `f` is met only up to `ε`. The exact form is
`stw99-problem-xxiii-rank-problem`. By `all-ranks-occur-iff-continuous-ranks-are-dense` it would be enough to find `e` with a
continuous rank function.
