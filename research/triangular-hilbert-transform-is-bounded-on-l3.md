---
rg: 2
id: triangular-hilbert-transform-is-bounded-on-l3
kind: claim
title: "The triangular Hilbert transform is bounded from L^3 x L^3 to L^(3/2) of the plane, also with a supremum over all truncations and in r-variation for every r > 2 (OpenAI)"
distinct_from:
  trilinear-hilbert-transform-bounded-on-l3: "That page is about three functions of one variable. This one is about two functions of two variables, each shifted in its own coordinate."
---

**ESTABLISHED (literature import)** by `triangular-hilbert-transform-is-bounded-on-l3-citation`. The result is OpenAI's, not ours.

For complex functions `F, G` in `L^3(R^2)` and `0 < s < t` put

    B_(s,t)(x,y)  =  integral over s < |u| < t of  F(x+u, y) G(x, y+u) du/u.

**Theorem.** For every `r > 2` there is a constant `C_r` such that, for all `F` and `G`, the function

    sup over all m and all 0 < t_0 < t_1 < ... < t_m of  ( sum over j of |B_(t_(j-1), t_j)(x,y)|^r )^(1/r)

has norm at most `C_r ||F||_3 ||G||_3` in `L^(3/2)(R^2)`.

**Consequences, by the paper.** The function `sup |B_(s,t)|` over all `s < t` has the same kind of bound. As `s` tends to 0 and `t` to infinity, `B_(s,t)` converges almost everywhere and in `L^(3/2)`; the limit is the triangular Hilbert transform of `F` and `G`. Paired with a third function in `L^3` it gives a bounded trilinear form.

**What it does not say.** The theorem is for the exponents 3, 3 and 3/2. Other exponents are not treated on this page.

Source: OpenAI, *Annular variation of the triangular Hilbert transform at the symmetric point*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Annular-variation-of-the-triangular-Hilbert-transform-at-the-symmetric-point-October-5-2026
