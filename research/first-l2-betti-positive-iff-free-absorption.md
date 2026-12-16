---
rg: 2
id: first-l2-betti-positive-iff-free-absorption
kind: claim
title: For finitely presented sofic ICC groups, L(G) = L(G * Z) holds exactly when the first L2-Betti number of G is positive
root: true
distinct_from:
  kleinian-factor-absorbs-iff-limit-set-not-sphere: that proves the statement for convex cocompact Kleinian groups; this is the general question.
  decaying-l2-cocycles-give-free-absorption: that proves one direction under a decay assumption on the cocycles.
---

**OPEN.** Now that all free group factors are isomorphic, the first L2-Betti number
is not an invariant of `L(G)`. The question left open by Shlyakhtenko
(arXiv:2610.19590, introduction) is whether `L(G)` still knows if it is zero: "the
question of whether `L(Gamma) = L(Lambda)` implies that the L2-Betti numbers
`beta_1^(2)(Gamma)` and `beta_1^(2)(Lambda)` must be simultaneously zero or non-zero
remains open". The statement in the title would characterise positivity inside the
von Neumann algebra, by absorption of a free copy of `L(Z)`. ICC (all nontrivial
conjugacy classes infinite) is needed: `F_2 x Z/2` has positive first L2-Betti number,
but `L(F_2 x Z/2)` has a centre and `L((F_2 x Z/2) * Z)` is a factor.

**Known.**

- *Absorption implies `beta_1^(2)(G) > 0`* for infinite finitely presented sofic `G`: otherwise
  `L(G)` is strongly 1-bounded (Shlyakhtenko, arXiv:1604.08606), and `L(G * Z)` is not.
  Details in Section 5 of `kleinian-absorption-from-smooth-boundary-functions`.
- *Conversely* for free products of two infinite groups (Shlyakhtenko, arXiv:2610.19590), for
  torsion-free convex cocompact Kleinian groups
  (`kleinian-factor-absorbs-iff-limit-set-not-sphere`), and for torsion-free
  groups with the strong Atiyah property whose exponentially decaying cocycles are
  dense (`decaying-l2-cocycles-give-free-absorption`), for example if
  `H^2(G; l^2(G))` is Hausdorff.

Where I looked (2026-12-15): arXiv:2610.19590v2, the OpenAI preprint, the newest arXiv
papers on free group factors, and two web searches. No other result on one-ended
groups was found.

## Attempts

1. **Run the flow for an arbitrary `l^2`-cocycle.** For every real `c : G -> l^2(G)` the
   derivation `u_g -> i t(c(g)) u_g`, `S -> 0` on `L(G) * W*(S)` is well defined and
   trace-free, and Step 1 of `weighted-l2-cocycles-integrate-proof` reduces everything
   to its essential skew-adjointness. *Where it breaks:* Nelson's theorem is applied with a
   weight `w >= 1` with `sum_j |c(h)(j)|^2 w(j) <= C w(h)`. Such a `w` has to grow
   exponentially along geodesics, so `c` has to decay exponentially. For merely square
   summable `c`, already `sum_j |c(h)(j)|^2 ||c(j)||^2` can be infinite, and the second
   iterate of the derivation leaves `L^2`. *What would revive it:* another proof of
   essential skew-adjointness, or density of decaying cocycles for all groups with
   `beta_1^(2) > 0`.
2. **Get decaying cocycles from the harmonic projection.** This works when 0 is
   isolated in the spectrum of the Laplacian on 1-cochains. *Where it breaks:* without
   a gap, functions of the Laplacian with exponentially decaying kernels only give
   cochains that are nearly closed, and a cochain that is not closed does not define a
   derivation on `CG`.
3. **Groups with parabolic elements.** With `w(x) = e^{2a d(o, xo)}` and Lipschitz `f`, (W)
   fails by a factor `log |h|` for `h` in a rank two parabolic subgroup, since
   `c_f(h)(j)` is only of size `1/|j-h|` on `Z^2`. *What would revive it:* functions `f` that
   are flat to second order at all parabolic points, uniformly in the size of the
   horoballs. Not worked out.
