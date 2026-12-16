---
rg: 2
id: zero-entropy-system-without-smooth-volume-model
kind: claim
title: "Some ergodic system of entropy zero is not conjugate to any smooth diffeomorphism of a compact manifold that preserves a smooth volume (OpenAI)"
---
**ESTABLISHED (literature import)** by `zero-entropy-without-smooth-volume-model-via-openai`. The theorem is due to
OpenAI, [*A zero-entropy system without a smooth positive-volume model*](https://github.com/openai/math/tree/main/preprints/A-finite-entropy-system-without-a-smooth-positive-volume-model-September-25-2026), 25 September 2026.

**In plain words.** Can every reasonable random process be realized as a smooth motion of a compact space that preserves volume? If
the motion is smooth, its entropy is finite. The question was whether this is the only obstruction. It is not: some process with
no entropy at all has no such model.

**Statement.** There is an ergodic invertible measure-preserving transformation `T` of a standard nonatomic probability space with
entropy `0` that is not measurably conjugate, after removing null sets, to any `C^infinity` diffeomorphism of a compact
finite-dimensional manifold preserving a strictly positive smooth probability density. The manifold may have a boundary and need
not be orientable, and its dimension is not bounded in advance.

**History, as told in the paper.** Lind and Thouvenot realized every ergodic system of finite entropy by a homeomorphism of the
two-torus that preserves Lebesgue measure. Smooth models exist if any invariant measure is allowed (Lind and Thouvenot; Quas and
Soo). So it is the combination of smoothness and smooth volume that fails.

**What it gives us.** For single transformations: having a smooth volume-preserving model is a real restriction beyond finite
entropy. Compare `krieger-subshift-embedding-theorem`: a subshift with smaller entropy than a given mixing shift of finite type
embeds in it as soon as the numbers of periodic points allow it. No page here depends on it yet.

**Not said.** An invariant measure that is only equivalent to volume, with a density that is not smooth or not bounded away from
zero, is not excluded.
