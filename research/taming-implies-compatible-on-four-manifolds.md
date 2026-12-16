---
rg: 2
id: taming-implies-compatible-on-four-manifolds
kind: claim
title: On a closed four-manifold every almost complex structure tamed by a symplectic form is compatible with one (OpenAI)
---

**ESTABLISHED (literature import)** by `taming-implies-compatible-on-four-manifolds-citation`. The result is OpenAI's, not ours.

Let `J` be a smooth almost complex structure on a closed connected smooth four-manifold. A symplectic form `omega` *tames* `J` if
`omega(v, Jv) > 0` for all nonzero tangent vectors `v`, and is *compatible* with `J` if in addition `omega(Ju, Jv) = omega(u, v)`.

**Theorem.** If some symplectic form tames `J`, then some symplectic form is compatible with `J`. The structure `J` stays the same; the
cohomology class of the form may change.

Let `b_2^+` be the positive index of the intersection form for the orientation given by `J`. If `b_2^+ = 1`, the class can be kept: every cohomology class of a taming form contains a compatible one.

**What it gives us.**

- A question of Donaldson (2006) is settled, so nobody needs to start on it. No page of ours uses it so far.
- *Take the edition of 6 October.* The edition of 23 September stated in a corollary that the taming classes are always the sums of a compatible
  class and an anti-invariant one (the class of a closed form with `alpha(Ju, Jv) = -alpha(u, v)`). The October edition proves this only when the space of anti-invariant classes has dimension
  `b_2^+ - 1`, and gives a four-torus where it fails without that condition. The main theorem is the same in both.

**What it does not say.** Nothing in higher dimensions, and nothing on Donaldson's separate conjecture, an a priori estimate for an equation
with prescribed volume form.

Source: OpenAI, *Taming implies compatibility on four-manifolds*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Taming-implies-compatibility-on-four-manifolds-October-6-2026
