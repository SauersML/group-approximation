---
rg: 2
id: iid-generators-dense-at-zero-rokhlin-supremum
kind: claim
title: At zero Rokhlin supremum, generating i.i.d. partitions of a Bernoulli shift are dense among i.i.d. partitions of the same distribution
distinct_from:
  zero-rokhlin-supremum-forces-bernoulli-collapse: that asks for one isomorphism between Bernoulli shifts of different base entropy at zero supremum; this is a genericity statement inside one Bernoulli shift, which gives those isomorphisms by the Baire category theorem.
  iid-generators-not-dense-at-positive-rokhlin-supremum: that proves the same density fails on every nonamenable group with positive supremum; this asks for it at supremum zero, where that obstruction is empty.
  bernoulli-classes-meager-on-central-locally-finite-hosts: that concerns conjugacy classes in the space of actions; this concerns partitions inside one fixed Bernoulli shift.
refuted_by:
  - tester-host-bernoulli-shifts-lack-right-inverses
---

**REFUTED (2026-12-16)** by `tester-host-bernoulli-shifts-lack-right-inverses`: over a certain two-generator finitely presented
group the Rokhlin supremum is `0` and the conclusion fails for every pair of bases. The text below was written while this was
open.

**Statement.** Let `G` be countably infinite with `h^Rok_sup(G) = 0`. Let `(K, κ)` and `(L, λ)` be finite bases
with `H(κ), H(λ) > 0`, and put `X = (K^G, κ^G)` with measure `µ`. Let `Ind_λ(X)` be the set of partitions
`ξ = {ξ_ℓ : ℓ ∈ L}` of `X` whose `G`-translates are independent with `µ(ξ_ℓ) = λ(ℓ)`, with metric
`d(ξ, ζ) = µ(ξ ≠ ζ)`. Then the generating partitions are dense in `Ind_λ(X)`.

**Status (2026-09-13).** The conclusion fails on every group with zero supremum, for every pair of bases of
different entropy (`spectral-gap-refutes-exactification-on-nonamenable-groups`). So the claim holds iff no countable
group has zero Rokhlin supremum, iff `every-group-has-positive-rokhlin-entropy-action`, and then it holds vacuously.
It carries no information toward a collapse.

**Payoff.** By route `zero-supremum-collapse-via-dense-iid-generators` and the Baire category theorem,
`K^G ≅ L^G` for all such bases with `Ind_λ(X)` non-empty. So all Bernoulli shifts of finite positive base
entropy over `G` would be isomorphic. That is the finite-entropy part of the strong form of
`zero-rokhlin-supremum-forces-bernoulli-collapse`. By the Status paragraph this payoff never materializes: the
density fails on the binary Leavitt unit group, Thompson's `V` and the tester host as soon as their supremum is zero.

**Model tests.**
- Sofic and amenable groups have `s = ∞` and fail the hypothesis. There the conclusion is false for
  `H(λ) < H(κ)`: `Ind_λ(X)` is non-empty but contains no generating partition.
- On nonamenable groups with `s > 0` the density fails for every pair of bases
  (`iid-generators-not-dense-at-positive-rokhlin-supremum`). At `s = 0` the bound used there,
  `H(γ | 𝒜) >= h^Rok_G(X) − h^Rok_G(𝒜)`, is `>= 0` and says nothing.
- Groups with `s = 0` are known since 2026 (`tester-host-has-zero-rokhlin-entropy`). There the claim fails.

## Attempts

- **Outer-entropy obstructions.** Empty at `s = 0`. Every free ergodic action has Rokhlin entropy `0`, so
  sub-additivity gives no lower bound on the distance from a generating partition to an i.i.d. partition.
- **Seward's perturbative factor theorem.** Not applicable. Theorem 9.2 of arXiv:1804.05269 returns a
  partition that is exactly Bernoulli over `Σ` near a given `ξ` only when `H(p̄) <= h^Rok_G(X | Σ)` and
  `h^Rok_(G,µ)(ξ | Σ)` is close to `H(p̄)`. At `s = 0` both force `p̄` to be trivial. Density needs an
  exactification step without entropy room: change an i.i.d. partition on a set of small measure so that it
  captures a prescribed finite partition and stays exactly i.i.d.
- **Predictable recodings capture nothing.** Let `ζ` be a process independent of `ξ` that also carries an
  invariant random order. Suppose `ξ'(g) = π_g(ξ(g))`, where `π_g` is a `λ`-preserving permutation of `L`,
  measurable in `ζ` and in `ξ` at sites earlier than `g`. Then `ξ'` is i.i.d. with law `λ` and independent of
  `ζ`.
  - Order a finite `F ⊆ G` by the random order.
  - Conditional on `ζ` and on `ξ` at the earlier sites, `ξ(g)` has law `λ`, so `ξ'(g)` has law `λ` and is
    independent of `ζ` and of `ξ'` at the earlier points of `F`.

  So the exact recodings that are easy to write down carry no information about the complement they would
  have to capture.
- **Krieger density.** Holds at `s = 0` (2026-09-13). Generating partitions are `d^Rok`-dense among all
  finite-entropy partitions of an ergodic action exactly when its Rokhlin entropy is `0`
  (`generators-dense-iff-zero-rokhlin-entropy`, from Seward's small-support generators). So every i.i.d.
  partition has generating partitions arbitrarily close to it, with the same window statistics up to any
  error, using two extra labels on a small set. The non-exact half of this claim is free, and the claim is
  purely an exactification statement.
- **Splitting (lane ex2-bernoulli-exactification, 2026-09-13).** For each pair of bases this claim is
  equivalent to `X_κ ≅ X_λ` together with DENSE(`X_λ`), density of automorphisms among endomorphisms
  (`iid-density-iff-collapse-and-endomorphism-density`). So the claim contains the finite total collapse.
  - DENSE fails for every finite base on nonamenable groups with positive supremum. At zero supremum it is posed
    as `zero-supremum-bernoulli-automorphisms-dense-in-endomorphisms`.
  - Route `iid-density-from-collapse-and-endomorphism-density` wires the two halves into this claim.
- **The payoff needs less (same lane).** The collapse does not need this claim. It is enough that each of two
  shifts has approximate right inverses by endomorphisms, `d(φ ∘ ζ, id) < ε`. The isomorphism then comes from
  category in the space of joinings (`bernoulli-isomorphism-from-approximate-right-inverses`, route
  `zero-supremum-collapse-via-approximate-right-inverses`). This claim implies that property.
- **Free subgroups (same lane).** On a group containing `F_2`, generating i.i.d. partitions are not dense for any
  pair of bases of different entropy, nor for `H(λ) >= log 4`, at every supremum
  (`ornstein-weiss-map-has-no-approximate-right-inverses`). A right inverse of the Ornstein–Weiss endomorphism would
  give an odd almost invariant vector for `F_2` on `L²_0` of a Bernoulli shift, which Kesten's spectral bound
  excludes. So this claim implies that no group with zero supremum contains `F_2`, and the routes through it cannot
  give a collapse over `V`.
- **Every nonamenable group (same lane).** Bowen's measurable free subrelation (`bernoulli-shifts-are-von-neumann-day`)
  replaces the free subgroup. The same spectral argument shows density fails for every pair of different entropies
  and for `H(λ) > log 4`, on every nonamenable group
  (`spectral-gap-refutes-exactification-on-nonamenable-groups`). Groups with zero supremum are nonamenable.
- **Where it dies.** Everywhere. The exactification the claim needs is refuted on every group where the hypothesis
  can hold. What remains open is only the equal-entropy case `H(κ) = H(λ) <= log 4`, which is DENSE(`X_λ`) and has
  no collapse consequence.
