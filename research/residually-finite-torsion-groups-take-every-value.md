---
rg: 2
id: residually-finite-torsion-groups-take-every-value
kind: claim
title: For every d at least 2, every real number in [0, d-1) is the first L2-Betti number of an infinite residually finite torsion group with d generators, so the error in Lück's approximation can be any of these numbers
distinct_from:
  torsion-groups-have-every-first-l2-betti-number: the theorem there says nothing about finite quotients of the limit group; here finite quotients separate its elements.
  simple-torsion-groups-have-every-l2-betti-number: an infinite simple group has no nontrivial finite quotients at all; this is the opposite extreme, with the same values.
---

Write `β(G)` for the first L2-Betti number and `b_1(G)` for the usual first Betti number of a group `G`.

**Theorem.** Let `d ≥ 2` and let `x` be a real number with `0 ≤ x < d - 1`. There is an infinite residually finite torsion group `T` with `d` generators and `β(T) = x`.

**Corollary.** Let `T` be as in the theorem, and let `T = Γ_0 ⊇ Γ_1 ⊇ Γ_2 ⊇ ...` be any sequence of normal subgroups of finite index with trivial intersection. Then `b_1(Γ_i)/[T : Γ_i] = 0` for all `i`, but `β(T) = x`.

**What it says.** For finitely presented residually finite groups `G` and chains `Γ_i` as in the corollary, `b_1(Γ_i)/[G : Γ_i]` converges to `β(G)` (Lück). Lück and Osin showed that this fails for some finitely generated groups, while `limsup b_1(Γ_i)/[G : Γ_i] ≤ β(G)` still holds (arXiv:1011.4739, Theorem 1.1). So for infinite residually finite groups with `d` generators the error lies between `0` and `d - 1`. It is never `d - 1`: then `β = d - 1`, the group is free, and for free groups there is no error. Every number in `[0, d-1)` occurs.

Together with `simple-torsion-groups-have-every-l2-betti-number` this shows that the set of possible values does not depend on how many finite quotients a group has: every value in `[0, d-1)` occurs for an infinite torsion group whose finite quotients see every element, and for one that has no finite quotient except the trivial group. (For one given finitely presented residually finite group the finite quotients do determine `β`, by Lück's theorem.) Both kinds of groups are limits of finite groups in the space of marked groups, so both are sofic. So the infinite sofic groups with `d` generators take the same values as all infinite groups with `d` generators.

**The idea.** In the construction of `torsion-groups-have-every-first-l2-betti-number` all relations have the form `v^n = 1`, and `n` may be a multiple of any number we like. So at every stage choose a finite quotient `Q` of the group that we have, and let all later exponents be multiples of the exponent of `Q`. Then `Q` stays a quotient for ever.

**What was known.** Lück and Osin (arXiv:1011.4739, Theorem 4.1): for every prime `p`, every `d ≥ 2` and every `ε > 0` there is an infinite residually finite `p`-group with `d` generators and `β ≥ d - 1 - ε`. They also note that `b_1(Γ_i) = 0` for torsion groups. So errors arbitrarily close to `d - 1` were known; new here, as far as we found, is that every value occurs exactly. The groups of Kionke and Schesler (arXiv:2401.04542) are hereditarily just infinite residually finite torsion groups with `d` generators and `β ≥ (d - 1)(1 - ε)`; they are not `p`-groups. Pappas (arXiv:1207.4650) realizes every positive real number as the `p`-gradient of a finitely generated residually-`p` torsion group; this is a different invariant. Protecting finite quotients by the choice of exponents is already in Osin (arXiv:0905.1322) and in Section 4 of Lück and Osin. Searched on 2026-12-16 by topic, one search for this statement and several for its neighbours. This is not a priority claim.

**For one prime.** Every value also occurs for residually finite `p`-groups, for every given prime `p`: see `residually-finite-p-groups-take-every-value`. The proof there is different and uses no hyperbolic geometry.

Route: `residually-finite-torsion-groups-take-every-value-proof`.
