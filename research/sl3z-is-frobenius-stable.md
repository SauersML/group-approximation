---
rg: 2
id: sl3z-is-frobenius-stable
kind: claim
title: SL_3(Z) is Frobenius stable (open)
distinct_from:
  blsw-real-lattice-frobenius-stability: that needs real rank at least three; SL_3(R) has rank two.
  contracted-subgroups-give-frobenius-stability: that would pass the stability of SL_3(Z) on to SL_3(Z[1/p]); it does not prove it for SL_3(Z).
---
**Open question.** Is `SL_3(Z)` stable for finite-dimensional unitary almost representations in the unnormalized Frobenius norm? We have no proof and no
disproof. F. Fournier-Facio, arXiv:2512.09180v2, names it as a good candidate for a residually finite Frobenius stable group without `(T_2)`.

**What is known.**
- For lattices in simple real groups of rank at least three there is a theorem of Bader--Lubotzky--Sauer--Weinberger, arXiv:2303.08943, on which `blsw-real-lattice-frobenius-stability` relies. The
  rank of `SL_3(R)` is two, so degree two is not covered.
- `SL_3(Z)` does not have `(T_2)`. B. Brueck, S. Hughes, D. Kielak and P. Mizerka, arXiv:2410.22310, give a finite-dimensional orthogonal representation `V` without nonzero invariant
  vectors that factors through `SL_3(Z/3)` and has `H^2(SL_3(Z); V)` nonzero. So the usual vanishing theorem does not apply. By the transfer the kernel `G'` of
  `SL_3(Z) -> SL_3(Z/3)` has `H^2(G'; Q)` nonzero. By `frobenius-stability-is-a-commensurability-invariant`, `SL_3(Z)` is stable if and only if `G'` is.
- By property (T) all classes of degree one vanish. So the cup product condition in `frobenius-stability-forces-degree-two-gap` holds trivially. We do not know whether
  the uniform bound in degree two holds. A failure of this bound on the representations of the finite groups `SL_3(Z/m)` would show that `SL_3(Z)` is not stable.
- If it is stable, so is `SL_3(Z[1/p])`, as far as `contracted-subgroups-give-frobenius-stability` applies.

**What would help.** A bound from below for the smallest nonzero singular value of `d : C^1 -> C^2` on the irreducible representations of `SL_3(Z/m)`, uniform in `m` (necessary for stability, not known to be sufficient), or a
sequence where it tends to zero (this would disprove stability). Or central extensions of `G'` with representations of dimension `k` and central character at distance `e` from 1, with
`k e^2 -> 0`. By `frobenius-stability-is-a-ground-state-trace-bound` stability is equivalent to a bound for the traces of matrices below twisted Laplacians.
