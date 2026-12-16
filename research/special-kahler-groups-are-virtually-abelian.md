---
rg: 2
id: special-kahler-groups-are-virtually-abelian
kind: claim
title: The fundamental group of every special compact Kähler manifold has an abelian subgroup of finite index (OpenAI)
distinct_from:
  special-varieties-have-two-step-nilpotent-monodromy: that is about the complex linear images of the groups of special quasi-projective varieties; this is about the whole group, for compact Kähler manifolds.
---

**ESTABLISHED (literature import)** by `special-kahler-groups-are-virtually-abelian-citation`. The result is OpenAI's, not ours.

Let `X` be a compact complex manifold of dimension `n`. The *Iitaka dimension* `kappa(X, L)` of a holomorphic line bundle `L` is minus infinity if no positive power of `L` has a nonzero section. Otherwise
it is the largest dimension of the images of `X` under the meromorphic maps that the sections of the powers define. `X` is *special* if for no `p` with `1 <= p <= n` there is a line bundle `L` with
`kappa(X, L) = p` and a nonzero map of sheaves from `L` to the holomorphic `p`-forms. A point is special.

**Theorem.** Let `X` be a connected smooth compact Kähler manifold of any dimension. If `X` is special, then `pi_1(X)` has an abelian subgroup of finite index.

**What it gives us.**

- *These groups are residually finite and amenable.* `pi_1(X)` is finitely generated because `X` is compact, so its abelian subgroup of finite index is finitely generated too; such a group is residually
  finite and amenable, and both properties pass to groups that contain it with finite index.
- By the paper the theorem covers all connected compact Kähler manifolds of Kodaira dimension zero, since a theorem of Campana says that they are special.
- By the paper the universal cover of a special compact Kähler manifold is holomorphically convex. So the surface of `surface-with-non-convex-universal-cover` is not special.
- For special quasi-projective varieties `special-varieties-have-two-step-nilpotent-monodromy` controls the complex linear images only, with class two in place of commutativity.

**What it does not say.** The finite index may depend on `X`, and torsion in the group is allowed. Varieties that are not compact are not covered.

Source: OpenAI, *The abelianity conjecture for special compact Kähler manifolds*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/The-abelianity-conjecture-for-special-compact-Kahler-manifolds-September-23-2026
