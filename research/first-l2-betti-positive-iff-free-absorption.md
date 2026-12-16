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
  `L(G)` is strongly 1-bounded and `L(G * Z)` is not
  (`no-free-absorption-when-first-betti-vanishes`).
- *Conversely* for free products of two infinite groups (Shlyakhtenko, arXiv:2610.19590), for
  torsion-free convex cocompact Kleinian groups
  (`kleinian-factor-absorbs-iff-limit-set-not-sphere`), and for torsion-free
  groups with the strong Atiyah property whose exponentially decaying cocycles are
  dense (`decaying-l2-cocycles-give-free-absorption`), for example if
  `H^2(G; l^2(G))` is Hausdorff.

Where I looked (2026-12-15): arXiv:2610.19590v2, the OpenAI preprint, the newest arXiv
papers on free group factors, and two web searches. No other result on one-ended
groups was found.

**Tests.** The equivalence passes the following ones, all with first L2-Betti number zero
and no absorption, and without any use of soficity: groups with property (T), products
of two infinite groups, and groups with an infinite amenable normal subgroup
(`no-free-absorption-when-first-betti-vanishes`). On the other side, a free product
`A * B` of two infinite property (T) groups has positive first L2-Betti number and absorbs.
So the rigidity of the free factors does not prevent absorption.

**Is soficity needed in the statement?** It is used only to show that zero implies no
absorption. The known proof needs that `G` is hyperlinear and that its relations satisfy the
determinant conjecture; for nonhyperlinear groups there are no matrix models to count.
The candidate that does not count matrices is Peterson's L2-rigidity (arXiv:math/0605033): `L(G * Z)` is
never L2-rigid, and nonamenable II_1 factors that are not prime, or have property Gamma,
or have property (T), are.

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
4. **Prove "zero implies no absorption" without soficity, through L2-rigidity.** One would
   like: if `G` is nonamenable and `beta_1^(2)(G) = 0` then `L(G)` is L2-rigid, or at least every
   closable derivation of `L(G)` into multiples of the coarse bimodule vanishes in
   Peterson's sense. *Where it breaks:* such a derivation is defined only on some weakly
   dense *-subalgebra of `L(G)`. Such a
   subalgebra need not contain any `u_g`, so the derivation does not restrict to a cocycle on
   `G`, and `H^1(G; l^2(G)) = 0` cannot be applied. In the known cases property (T), a
   tensor splitting or property Gamma replaces this restriction. *What would revive it:* a
   way to smooth a derivation of `L(G)` so that it becomes nearly a cocycle on `G`.
