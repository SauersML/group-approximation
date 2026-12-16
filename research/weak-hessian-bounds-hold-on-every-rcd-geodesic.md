---
rg: 2
id: weak-hessian-bounds-hold-on-every-rcd-geodesic
kind: claim
title: On an RCD(K,N) space with 1 < N < infinity a bounded continuous upper bound for the weak Hessian of a bounded Lipschitz function holds along every minimizing geodesic (OpenAI)
---

**ESTABLISHED (literature import)** by `weak-hessian-bounds-hold-on-every-rcd-geodesic-citation`. The result is OpenAI's, not ours.

Let `(M, d, m)` be a complete separable metric measure space whose measure has full support and is finite on bounded sets. Suppose that it is an `RCD(K,N)` space with `K` real and `1 < N < infinity`: it satisfies the curvature-dimension condition `CD(K,N)`, and its
Cheeger energy is quadratic. Let `F` be a bounded Lipschitz function and `G` a bounded continuous function on `M`.

The *weak Hessian* of `F` along the gradient field `Y` of a test function `g` with compact support is the functional
`H_F(Y,Y)(h) = - int div(hY) <grad F, Y> dm - int h <grad F, nabla_Y Y> dm` on Lipschitz functions `h` with compact support. Test functions are bounded Lipschitz functions in the domain of the Laplacian whose Laplacian is in `W^(1,2)`.

**Theorem.** Suppose that `H_F(grad g, grad g)(h) <= int h G |grad g|^2 dm` for every test function `g` with compact support and every such `h >= 0`. Then every minimizing geodesic `s : [0,1] -> M` of constant speed and length `L` satisfies
`(F o s)'' <= L^2 (G o s)` in the sense of distributions on the open interval `(0,1)`.

The point is that a single geodesic may lie in a set of measure zero, which the hypothesis does not see.

**What it gives us.**

- *Constant bounds.* If `G` is a constant `c`, the theorem says that `F(s(t)) - c L^2 t^2/2` is concave in `t` along every such geodesic; for `c = 0` the function `F` is concave along all of them.

**What it does not say.** The theorem is about upper bounds that are continuous and bounded, and about finite `N`. It does not say that `F` has second derivatives in `L^2`.

Source: OpenAI, *Weak Hessian bounds along every geodesic in RCD spaces*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/Weak-Hessian-bounds-along-every-geodesic-in-RCD-spaces-September-24-2026
