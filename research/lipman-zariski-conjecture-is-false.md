---
rg: 2
id: lipman-zariski-conjecture-is-false
kind: claim
title: Some singular normal affine complex surface has a free tangent sheaf of rank two (OpenAI)
---

**ESTABLISHED (literature import)** by `lipman-zariski-conjecture-is-false-citation`. The result is OpenAI's, not ours.

For a finitely generated integral `C`-algebra `A` let `Der(A)` be the `A`-module of `C`-linear derivations from `A` to `A`, that is, of algebraic vector fields on `Spec A`.

**Theorem.** There are a finitely generated normal integral `C`-algebra `A` of Krull dimension two and a maximal ideal `m` of `A` such that `Der(A)` is a free `A`-module of rank two and the local ring `A_m` is not regular. The surface can be
chosen smooth away from this one point.

**What it gives us.**

- The Lipman--Zariski conjecture, that a complex algebraic variety with locally free tangent sheaf is smooth, is false.
- *In every dimension at least two* (one line): for `B = A[x_1, ..., x_k]` the module `Der(B)` is the sum of `B` tensored with `Der(A)` over `A` and the free module on the `k` partial derivatives, so it is free of rank `k + 2`, and
  `Spec B` is normal and singular along an affine space of dimension `k`.
- *Blowing up at the module of derivations does not resolve every singularity.* For this surface each step is the identity, since the module is free already (the paper says so).

**What it does not say.** The conjecture stays true in the cases proved before, among them isolated singularities in dimension at least three, hypersurfaces, and Kawamata log terminal and log canonical spaces. By a theorem of Jörder no
basis of the tangent sheaf near the singular point here can consist of commuting vector fields.

Source: OpenAI, *A singular normal affine surface with free tangent sheaf*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/A-singular-normal-affine-surface-with-free-tangent-sheaf-September-23-2026
