---
rg: 2
id: kervaire-laudenbach-nonsingular-conjecture
kind: claim
title: Nonsingular one-variable equations inject their coefficient group
root: true
distinct_from:
  kervaire-laudenbach-holds-for-hyperlinear: that is the theorem for hyperlinear coefficient groups, established here and the reason this graph cares about the conjecture at all; this is the universally quantified statement over all groups, which that theorem leaves open outside the hyperlinear class.
  kl-violating-equation-over-leavitt-unit-group: that asks for one explicit violating equation over one group, and establishing it would refute this; per the kernel's semantics a refutation is its own claim, so the two coexist and only one can end up established.
  weak-kervaire-transfers-only-at-unimodular-degree: that is the scope statement about what the weak conjecture does and does not deliver; this is the strong statement itself, and the point of that node is that it is not a route into this one.
artifacts:
  - research/artifacts/kervaire-laudenbach-audit-2026-08-17.md
  - research/artifacts/kl-cyclic-orbit-audit-2026-08-24.md
  - research/artifacts/high-impact-literature-roots-audit-2026-08-31.md
---

For every group `G` and every `w in G * <t>` with `deg_t(w) = m != 0`, the
coefficient map

    G  -->  G_w  =  (G * <t>)/<<w>>

is injective.  Equivalently, every nonsingular one-variable equation
`w(t) = 1` has a solution in some group containing `G`.

This is the form used throughout this repository, after Nitsche--Thom
(see `kervaire-laudenbach-holds-for-hyperlinear` for their statement and the
citation correction).  It is **not** the weak conjecture — see
`weak-kervaire-transfers-only-at-unimodular-degree`.

**TRUE, by an unrefereed preprint (2026-12-15).**  It is the case of one equation
in one unknown of `nonsingular-systems-over-groups-are-solvable` (OpenAI,
5 October 2026, read in full here); see `kl-via-nonsingular-systems`.  So no
violating equation exists over any group, if that preprint is right.
Everything below predates this, including every sentence that calls the claim
open.

Earlier status.  Marimon--Pinsker, arXiv:2606.24741v2 (revised 10 August 2026), read
from source 2026-08-17: "it is a major open problem whether this phenomenon
might occur also for regular words", and "The one-variable case of this
question is the famous Kervaire-Laudenbach Conjecture, answered positively
for finite groups and for hyperlinear groups".

## Why it is a root of this graph

It is not this program's goal, and nothing here implies it.  It is a root
because this repository already runs a falsification lane through its
negation — `kl-violating-equation-over-leavitt-unit-group` feeding
`kl-violation-refutes-hyperlinearity-route` — and an external resolution
attempt was audited against that lane on 2026-08-17.  The attempt produced no
proof and no counterexample, but its reductions and obstructions are worth
keeping: they say what a counterexample must look like and they close five
attacks, two of which were live against the Leavitt lane.

There are positive results for approximation classes: hyperlinear
coefficients satisfy it (`kervaire-laudenbach-holds-for-hyperlinear`), and
the direct norm-corona argument in `kervaire-laudenbach-holds-for-mf`
proves it for MF coefficients as well. A counterexample must therefore be
neither hyperlinear nor MF. Nonsoficity or non-MF-ness alone supplies no
violating equation and does not decide the universal conjecture.

## What a certificate must contain

*Proof.*  By `kl-via-simple-envelope-reduction` it is enough to prove it for
two-generator nonabelian simple coefficient groups, and by
`kl-cyclic-orbit-perfect-kernel` that case is exactly the assertion that

    Q_w = N_m/<<w, alpha(w), ..., alpha^(m-1)(w)>>_(N_m)

is nontrivial for every such `S`, `m` and `w`.  Here
`N_m = (*_{i=0}^{m-1} t^i S t^{-i}) * <t^m>` and `alpha` is conjugation by
`t`.  This is sharper than merely asking for a proper quotient: `Q_w` is
forced before any certificate is chosen, is perfect, and has no nontrivial
finite quotient.  When `S` is two-generated it is finitely generated and has
no nontrivial finite-dimensional linear representation.  Thus homology,
finite quotients, residual finiteness and exact finite-dimensional linear
separation cannot detect the required survivor.

*Disproof.*  A group `G`, a word `w in G * <t>` with `deg_t(w) != 0`, a
nontrivial `a in G`, and an explicit finite identity
`a = prod_j u_j w^{e_j} u_j^{-1}` in `G * <t>`.  The identity is the whole
certificate: everything else in the reduction package follows from it.

## Attempts

**2026-09-07: exact roots and the common approximation radical.**
`nonsingular-equations-preserve-matrix-certificates` supplies a complete
one-variable matrix-degree proof and proves exact conservation of all old
coefficient certificate constants after adjoining the equation.
`nonsingular-adjunction-preserves-approximation-radicals` then proves
`ker(G->G_w) <= Rad_MF(G) intersect Rad_hyp(G)`, with equality of the
radical pullbacks, and `kervaire-laudenbach-holds-for-mf` gives an MF
solution overgroup for MF coefficients. The attempted final step was to
separate every nontrivial coefficient by those representations. That step
fails to address elements already in the common radical. No argument
eliminating that possible kernel, and no nonsingular normal-closure
counterexample identity, was obtained. The universal claim remains OPEN.

The full proof and quantitative old-relator cost bound are in
`research/artifacts/nonsingular-equations-and-approximation-radicals.md`.

Six lanes were run against this repository's material on 2026-08-17 and all
six died at an identified step; `research/artifacts/kervaire-laudenbach-audit-2026-08-17.md`
carries the arguments.

1. **Magnus / near-identity fixed point.**  Solve the equation formally in a
   filtered ring and read the root off the fixed point.  *Dies* at
   `near-identity-embedding-forces-residual-nilpotence`: coefficients living
   in `1 + I` are residually nilpotent, and the reduction sends every
   counterexample into a simple, hence perfect, group.  Recorded as
   `kl-via-magnus-near-identity-fixed-point`.
2. **Hilbert-hotel block shift.**  Absorb the equation by rearranging
   infinitely many copies.  *Dies* at
   `block-monomial-root-forces-permutation-order`: the permutation part of
   `w(T)` is `sigma^m`, which is the identity at the only degree where the
   weak problem is hard.  Recorded as `kl-via-block-shift-hilbert-hotel`.
3. **Infinite-dimensional amplification**, and **existential closure**.
   *Both die* at `overgroup-room-does-not-supply-a-root`: each is a verbatim
   restatement of the conjecture, not a reduction of it.  Recorded as
   `kl-via-infinite-dimensional-amplification` and
   `kl-via-existentially-closed-overgroup`.
4. **Import a claimed proof of the weak conjecture.**  *Dies twice*: at
   `weak-kervaire-transfers-only-at-unimodular-degree`, because the weak
   conjecture's content is confined to `m = ±1` and the transfer is to
   unimodular injectivity only; and at
   `kawauchi-weak-kervaire-rests-on-unresolved-inputs`, because the claimed
   proof's own supporting manuscript states its dependence on the smooth
   unknotting and smooth 4D Poincaré conjectures.  Recorded as
   `kl-via-weak-conjecture-import`.
5. **Extend the hyperlinear proof by weaker approximation.**  Not refuted and
   *deferred*, as `window-controlled-finite-dimensional-root-theorem`: the
   Gerstenhaber--Rothaus degree argument needs a root whose whole evaluation
   path stays inside the window where the approximate representation is
   multiplicative and separating.  Point-strong approximation and nontracial
   state seminorms are not known to supply this; that is a gap in them, not a
   theorem against them, so nothing is invalidated.
6. **Binate-group and acyclic swindles.**  *Deferred*, and recorded here
   rather than as a node: they preserve homology, and the missing statement —
   that every finite set of coefficient inequations survives imposing
   `w = 1` — is the conjecture itself.

Three further lanes were resolved on 2026-08-24 by the cyclic-orbit kernel
calculation.

7. **Finite nonabelian normal-rank certificate.**  *Dies* at
   `kl-cyclic-orbit-perfect-kernel`: any such certificate would leave a
   nontrivial finite quotient of `Q_w`, but no such quotient exists.  Recorded
   as `simple-kl-via-finite-quotient-certificate`.
8. **First `l2`-Betti number in place of finite quotients.**  *Dies* at
   `torsion-breaks-l2-normal-rank-bound`: Osin--Thom construct simple torsion
   groups with arbitrarily large first `l2`-Betti number, although every
   nontrivial element normally generates a simple group.  Recorded as
   `simple-kl-via-l2-betti-normal-rank`.
9. **Chen's universal one-half surface estimate.**  *Dies as a numerical
   endgame* at `chen-half-complexity-does-not-force-injectivity`.  For a
   minimal identity using `k` conjugates, Chen's bound only gives
   `k - 1 >= k/2`, compatible with every `k >= 2`; the contradiction needs
   coefficient one, which is exactly the torsion-free/`infinity`-RF regime.
   Recorded as `simple-kl-via-chen-half-complexity`.

**2026-09-11: second homology and central extensions.**
`central-extension-kl-schur-criterion` settles the conjecture over central
extensions of a coefficient group whose own adjunction injects, up to one
homological condition. The multiplier must kill the Schur kernel
`ker(H_2(Q) -> H_2(Q_w))`, and that map is onto by
`nonsingular-adjunction-never-enlarges-schur-multiplier`. So a failure whose
killed coefficient is central needs a nonzero Schur kernel.

Any nonzero Schur kernel puts a central element in the hyperlinear radical of
a central extension (`schur-kernel-lies-in-hyperlinear-radical`). This holds
even over a residually finite coefficient group, and even when no coefficient
dies. Finite coefficient groups, amenable coefficient subgroups and aspherical
adjunctions have zero Schur kernel.

The reduced simple form of a counterexample has no center, so this does not
shorten `kl-holds-over-two-generator-simple-groups`. What it adds is a
degree-two falsification instrument,
`some-nonsingular-equation-has-nonzero-schur-kernel`, next to the degree-one
one.

A seventh non-attempt worth writing down because it looks tempting from
inside this program: nonsoficity and non-MF-ness of a group are not evidence
that it violates this claim.  They supply no equation and no identity.

**2026-09-13: central torsion, no approximation input.**
`kl-holds-over-central-extensions-of-torsion-free-groups` proves the conjecture
for every central extension of a torsion-free group, at every amenable
`t`-shape, in particular at exponent sum `±1`. So it holds over every group
whose elements of finite order are all central. That includes covers that are
not residually finite, such as preimages in Deligne's cover of torsion-free
subgroups of `Sp_4(Z)`, whose hyperlinearity is open. The proof uses
Forester--Rourke asphericity and then the Schur criterion. It says nothing at
non-amenable shapes or over non-central torsion.

**2026-09-17: non-central torsion over locally indicable kernels, and where
the certificate dies.**
`kl-regular-roots-lift-through-locally-indicable-kernels` treats the mating
opposite to Klyachko--Mikheenko: locally indicable kernel, finite quotient.
Let `H <| G` be locally indicable. Embed `G` in `Map(Gamma, H) ⋊ Gamma` for an
overgroup `Gamma` of `G/H` that contains a root `tau` of the image `w-`. The
equation then becomes a square system over `H` whose matrix is the Fox
derivative `D`. Howie's systems theorem solves the system when `D` has no left
annihilator.

- **Explicit class.** `w = V g` with `V in H * <t>` and `gcd(m, ord(gH)) = 1`,
  over any locally indicable-by-`C_d` group. For `d = 6` these groups are
  locally `p`-indicable for no prime.
- **Universal root.** The annihilator of `D` is `pi_2` of the relative
  presentation complex of `<G/H, t | w->`. So asphericity over the quotient
  lifts the conjecture to every locally indicable extension.
- **Obstruction.** `kl-amenable-regular-roots-lie-in-the-coefficient-group`:
  over a finite `F = G/H`, the Fox derivative at a root generating a finite or
  amenable group other than `F` always has a left annihilator. At every
  infinite root its l2-kernel has dimension at least `1/|F|`. The proof pushes
  the Fox formula to `Z[Gamma/F]` and counts dimensions there. So amenable
  regular roots are units of `Q[F]` at roots in `F`. Anything more has to be a
  non-zero-divisor of `Z[Gamma]` with a nonzero l2-kernel over a non-amenable
  `Gamma`. The Atiyah and approximation arguments cannot certify such an
  element.
- **Blind words.** `t^m c` with `gcd(m, ord c) > 1` has no regular root. So has
  `c^2 t^(-1) c^5 t c^5 t^(-1) c` over `C_6`, of degree `-1`, whose universal
  root group `B_3/<<sigma_1^6>>` is amenable. Degree `±1` over finite groups is therefore
  not reachable by this method in general.
- **Dies on simple groups.** Like every kernel/quotient mating, it cannot reach
  the reduced simple form of a counterexample, because over a simple `G` the
  kernel is `1` or `G`.
