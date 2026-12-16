---
rg: 2
id: nonhyperlinear-hyperbolic-iff-stable-quotientless-proof
kind: route
title: Make the hyperlinear radical surject onto a common Kazhdan quotient, and read triviality as stability
target: nonhyperlinear-hyperbolic-iff-stable-quotientless
requires:
  - olshanskii-g-subgroup-quotient-theorem
  - torsion-free-hyperbolic-kazhdan-partner-exists
  - hyperlinear-flexibly-hs-stable-group-is-residually-finite
---

For a nonprincipal ultrafilter `w` on the natural numbers and dimensions `d_n`, write `M` for the tracial ultraproduct of
the `M_(d_n)(C)`. A countable group is hyperlinear iff it embeds in some `U(M)`. Subgroups and finite direct products of hyperlinear
groups are hyperlinear, and hyperlinearity is a local property: there is a constant `delta > 0` such that a countable
group is hyperlinear iff for every finite set `F` and every `eps > 0` some map to a unitary group `U(d)` is multiplicative on `F` up to
`eps` and sends any two distinct elements of `F` to unitaries at distance at least `delta`, in the normalized 2-norm.

**The radical.** For a countable group `K` let `Rad(K)` be the intersection of the kernels of all homomorphisms from `K` to
hyperlinear groups.

- (F1) If `phi : K -> K_1` is a homomorphism, then `phi(Rad(K)) <= Rad(K_1)`: compose homomorphisms.
- (F2) If `Rad(K) = 1`, then `K` is hyperlinear. For a finite `F <= K` choose for each nontrivial `x^-1 y`, `x, y in F`, a homomorphism to a
  hyperlinear group that does not kill it. The product of these finitely many homomorphisms maps `K` onto a countable
  hyperlinear group and is injective on `F`. Now use locality.

## (1) => (2)

Let `G_0` be a hyperbolic group that is not hyperlinear, and let `T` be a torsion-free non-elementary hyperbolic Kazhdan group
(`torsion-free-hyperbolic-kazhdan-partner-exists`). Put `L = G_0 * T`. It is hyperbolic, and non-elementary since it
contains `T`. For a non-elementary subgroup `X` of `L` let `E(X)` be the unique maximal finite subgroup of `L` normalized by `X`.

- **`E(T) = 1` and `E(L) = 1`.** In the Bass--Serre tree of `L = G_0 * T` edge stabilizers are trivial, so a nontrivial finite
  subgroup `F` fixes exactly one vertex. If `T` normalizes `F`, then `T` fixes this vertex. The only vertex fixed by the infinite
  group `T` is the one with stabilizer `T`, so `F <= T`, and `F = 1` because `T` is torsion-free. The finite group `E(L)` is normalized by
  `L`, hence by `T`, so also `E(L) = 1`.
- **`R = Rad(L)` is non-elementary with `E(R) = 1`.** By (F2) `Rad(G_0) != 1`, and by (F1) `Rad(G_0) <= R`. So `R` is a nontrivial
  normal subgroup. It is infinite, because a finite normal subgroup lies in `E(L) = 1`. It is not virtually cyclic, because
  then `L` would preserve its two limit points and be elementary. An infinite subgroup of a hyperbolic group that is not
  virtually cyclic is non-elementary. For `l in L` the finite group `l E(R) l^-1` is normalized by `l R l^-1 = R`, so it
  equals `E(R)`. So `E(R)` is a finite normal subgroup of `L`, and `E(R) = 1`.

By `olshanskii-g-subgroup-quotient-theorem`, applied to the subgroups `T` and `R` of `L`, for which `E(T) = E(R) = E(L) = 1` (the theorem
does not ask that `R` be finitely generated), there
is an epimorphism `phi : L -> Q` onto a non-elementary hyperbolic group with `phi(T) = phi(R) = Q`. Then `Q` has property (T), as a
quotient of `T`, and `Q = phi(Rad(L)) <= Rad(Q)` by (F1). So every homomorphism from `Q` to a hyperlinear group is trivial, and
`Q` is infinite.

## (2) => (3)

Let `Q` be as in (2). Finite groups are hyperlinear, so `Q` has no nontrivial finite quotient. Let `pi_n : Q -> U(d_n)` be an asymptotic
representation: `||pi_n(gh) - pi_n(g) pi_n(h)||_2 -> 0` for all `g, h`. For every nonprincipal ultrafilter `w` it defines a homomorphism
`Q -> U(M)`. Its image is a countable subgroup of `U(M)`, hence hyperlinear, so the homomorphism is trivial, that is
`lim_w ||pi_n(g) - 1||_2 = 0`. This holds for all `w`, so `||pi_n(g) - 1||_2 -> 0` for each `g`. The trivial representations in `U(d_n)` are
therefore asymptotic to `pi_n`, and `Q` is strictly HS-stable.

## (3) => (4)

An infinite group with no nontrivial finite quotient is not residually finite. Strict stability implies flexible stability,
with `D_n = d_n`, in both versions.

## (4) => (1)

Let `Q` be hyperbolic, not residually finite, and flexibly HS-stable. Hyperbolic groups are finitely generated. If `Q` were
hyperlinear, it would be residually finite by `hyperlinear-flexibly-hs-stable-group-is-residually-finite`, which uses the weaker version
of flexibility. So `Q` is not
hyperlinear. `QED`

## The remark that (3) is (2) for the same group

This section supports the second bullet of "Meaning" and is not used above. Let `Q` be infinite, finitely generated, with no nontrivial finite
quotient. If `Q` has no nontrivial homomorphism to a hyperlinear group, then `Q` is strictly stable by the proof of (2) => (3).

Conversely, let `Q` be flexibly stable, in either version; strict stability is a special case. By Malcev's theorem every finite-dimensional unitary representation of `Q` has residually finite image, so
it is trivial. So every asymptotic representation `pi_n` of `Q` satisfies `||pi_n(g) - 1||_2 -> 0` for all `g`. Let `f` be a homomorphism from `Q` to a
hyperlinear group. The group `f(Q)` is countable and hyperlinear. Let `F_1 <= F_2 <= ...` be finite sets with union `f(Q)`. By locality there are
maps `s_n : f(Q) -> U(d_n)` that are multiplicative on `F_n` up to `1/n` and send any two distinct elements of `F_n` to unitaries at distance at
least `delta`. Then `s_n . f` is an asymptotic representation of `Q`, so `s_n(f(a)) -> 1` for every `a in Q`, and `s_n(1) -> 1`. If `f(a) != 1`, then
`||s_n(f(a)) - s_n(1)||_2 >= delta` for all large `n`, a contradiction. So `f` is trivial.
