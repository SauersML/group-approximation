---
rg: 2
id: scalar-curvature-bounds-simplicial-volume
kind: claim
title: The total negative scalar curvature of a closed n-manifold is at least a constant a_n times its simplicial volume (OpenAI)
distinct_from:
  simplicial-volumes-of-one-group-accumulate-at-zero: that is about which values simplicial volume takes; this bounds it by curvature.
---

**ESTABLISHED (literature import)** by `scalar-curvature-bounds-simplicial-volume-citation`. The result is OpenAI's, not ours.

For every `n >= 3` there is a constant `a_n > 0` such that for every closed connected oriented smooth `n`-manifold `M` and every Riemannian metric `g`,

    integral over M of max(0, -Scal_g)^(n/2) dV_g  >=  a_n ||M||,

where `||M||` is the real simplicial volume.

**What it gives us.**

- Bounded cohomology controls curvature: whenever one of our pages shows `||M|| > 0`, every metric on `M` has a definite amount of negative
  scalar curvature. This applies to closed oriented smooth aspherical manifolds of dimension at least three with hyperbolic fundamental group, whose simplicial volume is
  positive (Gromov, Mineyev).
- The other way round, a metric with nonnegative scalar curvature forces `||M|| = 0`. This is not a new consequence: it is the companion's
  theorem from which the proof starts.
- `simplicial-volumes-of-one-group-accumulate-at-zero` gives, for one fixed group, manifolds with arbitrarily small positive `||M||`. So the
  lower bound can be arbitrarily small for manifolds with one and the same fundamental group.

**What it does not say.** The value of `a_n` is not given in the introduction. The proof uses a vanishing theorem from a companion paper of OpenAI on scalar
curvature and rational inessentiality, which was not opened here.

Source: OpenAI, *An integral scalar curvature bound for real simplicial volume*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/An-integral-scalar-curvature-bound-for-real-simplicial-volume-October-5-2026
