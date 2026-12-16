---
rg: 2
id: bilipschitz-charts-at-regular-rcd-points
kind: claim
title: Every regular point of a noncollapsed RCD(K,n) space, n at least two, has an open neighbourhood that is bi-Lipschitz to an open set in R^n, with a constant that depends only on n (OpenAI)
---

**ESTABLISHED (literature import)** by `bilipschitz-charts-at-regular-rcd-points-citation`. The result is OpenAI's, not ours.

Let `n >= 2` be an integer and `K` a real number. A *noncollapsed* `RCD(K,n)` space is a complete separable geodesic space `(X, d)` whose measure is the `n`-dimensional Hausdorff measure, with full support and finite on bounded sets, such that the condition
`CD(K,n)` holds and the Cheeger energy is quadratic. A point is *regular* if every pointed Gromov--Hausdorff tangent there is isometric to `R^n`.

**Theorem.** For every `n >= 2` there is a constant `L_n >= 1` such that every regular point `p` of every noncollapsed `RCD(K,n)` space `X`, for every real `K`, has an open neighbourhood `U` with a homeomorphism `F` from `U` onto an open set in `R^n` and
`d(x,z)/L_n <= |F(x) - F(z)| <= L_n d(x,z)` for all `x, z` in `U`.

**Corollary.** Some open subset of `X` contains all regular points, has a complement of measure zero, and has a countable atlas of such charts; the changes of charts are bi-Lipschitz with constant `L_n^2`.

**What it does not say.** The size of `U` depends on the space and on the point. The open set in the corollary may contain points that are not regular, and the set of regular points is not claimed to be open. The charts are not claimed to have a Hölder continuous metric tensor; by
examples of Colding and Naber (2013) such coordinates need not exist.

Source: OpenAI, *Bi-Lipschitz Coordinates at Regular Points of Noncollapsed RCD Spaces*, 25 September 2026, https://github.com/openai/math/tree/main/preprints/Bi-Lipschitz-Coordinates-at-Regular-Points-of-Noncollapsed-RCD-Spaces-September-25-2026
