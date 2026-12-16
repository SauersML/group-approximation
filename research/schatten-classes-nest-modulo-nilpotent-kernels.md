---
rg: 2
id: schatten-classes-nest-modulo-nilpotent-kernels
kind: claim
title: Passing from Schatten exponent q to a larger finite exponent r costs only a torsion-free nilpotent normal subgroup of class less than r/q
distinct_from:
  bdl-deligne-type-two-norm-inapproximability: that compares two norms under a stability hypothesis or for a finite normal subgroup; this compares the approximation classes of an arbitrary group.
  total-collapse-finite-test: that gives, for finitely generated groups without hyperlinear quotients, one collapse in all unitarily invariant norms; this keeps track of individual elements in an arbitrary countable group.
  schatten-p-ratio-data-defeat-tensor-replica-amplification: that rules out one method for normalized lengths; this gives a positive comparison for unnormalized norms.
---

Norms are unnormalized Schatten norms, `0 < q <= infinity`, with `q = infinity` the operator norm. A sequence of maps
`phi_n : G -> U(d_n)` is an `S_q`-asymptotic homomorphism if `||phi_n(x)phi_n(y) - phi_n(xy)||_q -> 0` for all `x, y` in `G`. It kills `g`
if `||phi_n(g) - 1||_q -> 0`. Let `F_q` be the class of countable groups in which every `g != 1` survives some
`S_q`-asymptotic homomorphism. One sequence can then be chosen for all `g`. `F_infinity` is the class of MF groups, in the sense
of an embedding in the unitary group of the norm corona `prod M_(d_n) / sum M_(d_n)`. No trace is required.

1. **Kernel.** Let `G` be in `F_q` and `q < r <= infinity`. There is a torsion-free normal subgroup `N` of `G` with `G/N` in `F_r`. If
   `r < infinity`, `N` can be taken nilpotent of class at most `ceil(r/q) - 1`.
2. **Nesting.** If `G` has no nontrivial torsion-free abelian normal subgroup, then `G` in `F_q` implies `G` in `F_r` for all
   `q <= r < infinity`.
3. **Fock space.** `F_2` is contained in the class of hyperlinear groups, and `F_1` in the class of MF groups.
4. **Hyperlinearity.** Let `0 < q < 2`. The hyperlinear residual of a group in `F_q` is torsion-free and nilpotent, of class at most
   `ceil(2/q) - 1`. So for `1 <= q < 2` it is abelian, and groups in `F_q` without nontrivial torsion-free abelian normal
   subgroup are hyperlinear.
5. **Torsion.** If an element `h != 1` of finite order is killed by every operator-norm asymptotic homomorphism of `G`, then it is
   killed by every `S_q`-asymptotic homomorphism, for every `q`. So such a `G` lies in no `F_q`.

**The kernel of one sequence can be nontrivial.** The natural `n`-dimensional representations of the integer Heisenberg group send
the central generator to `e^(2 pi i/n)`, at distance `n^(1/q) |e^(2 pi i/n) - 1|` from `1`. It survives for `q = 1` and is killed for every `q > 1`.
The group is residually finite, so it lies in every `F_q` through other sequences.

**The other direction fails at 1.** A finitely generated solvable group lies in `F_r` for every `r > 1` and in no `F_q` with `0 < q <= 1`:
`solvable-group-imitated-in-p-norm-only-above-one`. So `F_r` is not contained in `F_q` for `q <= 1 < r`. We do not know a group in `F_r`
and not in `F_q` for `1 < q < r < infinity`.

**Earlier special case.** Bachner, Dogon and Lubotzky, arXiv:2508.17392, Proposition 1.7: if `N` is a finite normal subgroup, `G/N` is
in `F_r` and `G` is in `F_q` with `q <= r`, then `G` is in `F_r`.

**Open** (short literature search, 2026-12-15).
- Whether `F_q` is contained in `F_r` for all `q < r`. Item 3 gives this for `q = 1`, `r = infinity`.
- Whether `F_q` is contained in the hyperlinear groups for `q` other than `2`, or in the MF groups for finite `q` other than `1`.
