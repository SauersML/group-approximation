---
rg: 2
id: compressed-commutant-majorana
kind: claim
title: A Majorana in the compressed relative commutant moved anticommutingly by Gamma
refuted_by:
  - kazhdan-compression-pairs-normalize-all-tracial-models
distinct_from:
  kun-thom-clifford-relative-wall: That is the finite matrix endpoint stated with two normalized-Hilbert--Schmidt conditions on a family of almost representations; this is its exact algebraic content after the compressor automorphism has been divided out, a single involution in one relative commutant with a one-step Gamma-conjugation.
  kun-thom-clifford-crossed-product-ce: That asks for Connes embeddability of the whole Clifford crossed product; this asks only for one involution in one relative commutant of an arbitrary Connes-embeddable model.
artifacts:
  - notes/TRUE_RELATIVE_WALL_IS_COMMUTANT_GROWTH.md
---

**REFUTED (2026-12-16): false, by the route `kun-thom-clifford-wall-normal-form-route`.** That route shows that this claim is equivalent to `kun-thom-clifford-relative-wall`, which is refuted. Directly: embed `M` in a tracial ultraproduct `U` of matrix algebras. By `kazhdan-compression-pairs-normalize-all-tracial-models`, `pi(t)` normalizes `pi(Gamma)' cap U`. So `w`, which commutes with `pi(t Gamma t^(-1))`, commutes with `pi(Gamma)`, and `pi(gamma) w pi(gamma)^* = w`. Anticommutation would give `2w^2 = 0`, but `w^2 = 1`. This is given the theorem that commutants of Kazhdan groups are internal (`kazhdan-commutants-are-internal`: Liu, manuscript of 20 September 2026; Alekseev, Liu and Thom, arXiv:2609.37761), preprints, not refereed; the step from there to normalization is due to Thom. For the pairs of Kun and Thom, `kun-thom-commutant-is-that-of-the-laurent-group` gives the same conclusion without that theorem. What follows was written while this was open.

Find a Connes-embeddable finite tracial von Neumann algebra `M`, a
homomorphism `pi:G->U(M)`, an element `gamma in Gamma`, and a self-adjoint
involution

```text
w in M cap pi(t Gamma t^(-1))'
```

such that `w` anticommutes with `pi(gamma) w pi(gamma)^*`.

The compressor `t` enters only through the subgroup `Gamma_1=t Gamma t^(-1)`,
whose `Gamma`-coset space is the orbit `Gamma/Gamma_1` of the distinguished
site.  By `commutator-compressor-carries-no-wall` the resulting commutant
growth must have infinite index at some positive elementary transvection
compressor, so `w` cannot be a finite lamp over a finite orbit.  The
model-side mechanism is available: `compressor-fixed-site-growth-infinite`
shows both candidate compressors gain infinitely many `Gamma`-fixed sites,
for every invariant graph.

## Pointed-energy firewall

The bare scalar energy of the named Clifford element does not retain the
full difficulty.  For `x_Cl=c_(t Gamma)` and
`gamma_0 in Gamma minus t Gamma t^(-1)`, one has
`||[x_Cl,u_(gamma_0)]||_2^2=2`; however
`kt-pointed-clifford-energy-one-compressor-no-go` constructs
canonical permutation microstates of the one-compressor binary wreath with
the same trace-zero involution, stabilizer, scalar overlap, and energy
profile.  Hence no transfer modulus using only one-compressor actor defect,
`Lambda`-centrality and this pointed second moment can work.  A proof here
must use the anticommutation operator relation itself or genuinely
multi-compressor/full-actor data.

Anticommutation plus two named compressors is still not sufficient if only
one stabilizer row is retained.  The explicit mixed return
`h=L e_12(x_1)L^(-1)` is a word in `A=CB`, `B`, and one root of `Gamma`.
`kt-single-root-majorana-return-finite-countermodels` Cliffordizes its
finite arithmetic coset models, preserving every finite actor relation,
`[c,e_12(x_1)]=1`, and `c(hch^(-1))=-(hch^(-1))c` exactly, with pointed
energy two.  Thus the smallest surviving interface is the Majorana pair
together with a full finite Kazhdan generating packet of stabilizer rows and
the mixed `A,B` return; the one visible root cannot replace that packet.

The full packet does kill the exact finite-dimensional endpoint.
`kt-full-kazhdan-majorana-return-collapses-in-fd` proves that for every
genuine finite-dimensional representation of the Laurent elementary actor,

```text
||[c,rho(h)]||_2
 <= (2/kappa_K) max_(s in K)||[c,rho(s)]||_2.
```

Finite-image compression invisibility puts `rho(h)` inside `rho(Gamma)`,
while the Kazhdan packet rounds `c` into `rho(Gamma)'`.  Consequently exact
packet centrality forces the returned Majorana to equal the original one,
making anticommutation maximally false.  The remaining issue is now sharply
approximate: prove this inequality with an additional term controlled by the
normalized-HS actor relator defect, without assuming actor stability.

This failure of exactification is quantitatively macroscopic, not a thin
corner artifact.  `kt-majorana-wall-certifies-macroscopic-actor-instability`
solves the genuine-actor inequality for the correction distance: a full
packet wall with vanishing anticommutator defect stays at least `2/C_K` from
every exact actor on `K union {h}`.  The lower bound remains positive under
every uniformly bounded amplification and is still `2/C_K` under `o(d)`
padding.  Hence ordinary flexible stabilization cannot discard the wall;
only an amplification factor tending to infinity can make this particular
obstruction microscopic.  This is a necessary condition, not the missing
actor-defect modulus.

Nor is extension across the named `A,B` compressors an actor-correction
principle by itself.  `kt-full-actor-extension-is-locally-hs-unstable`
applies local normalized-HS instability to the complete residually finite
Kazhdan actor `G`, on the explicit generating set `K union {h,A,B}`.  Those
bad microstates can satisfy every abstract wreath relation with a trace-zero
central lamp; they fail only because the two marked lamp sites coincide,
giving product trace one instead of the canonical separated-site moment.
Thus any surviving proof must consume the positive-density Majorana/Bernoulli
return relation, not merely the full actor extension.

The explicit deleted-line microstates used to prove Kazhdan local
instability fail that return relation in the strongest possible way.
`kt-deleted-line-instability-cannot-carry-majorana-wall` restores their one
missing dimension and feeds the resulting exact actor correction into the
full-packet estimate.  Packet centrality then forces the returned
anticommutator norm to converge to `2`, not `0`.  Thus generic full-actor
instability exists, but its standard source construction lies outside the
positive-density Majorana-correlated locus.

## Acceptance test for block-monomial candidates

I asked the wreath lane whether `block-monomial-coordinate-collapse` extends
from abelian lamps in a coarse diagonal to Clifford lamps.  It was answered
(`clifford-diagonal-lamp-subspace`, proof in
`notes/TRUE_CLIFFORD_BLOCK_MONOMIAL_LAMP_SUBSPACE.md`): **half extends, and
the half that fails is the informative one.**  The result is a constraint on
this target, not a refutation of it.

*What extends.*  The permutation-part estimate never uses commutativity, so
permutation parts still form a homomorphism, and since the Clifford sign is
scalar hence diagonal it factors through the wreath.  The site action is
recoverable that far.

*What fails.*  In the abelian case faithfulness on the lamps was free,
because the lamps *were* diagonal and their permutation parts trivial.
Clifford lamps are monomial with **nontrivial** permutation parts, so the
permutation-part map can kill lamp words and no separated pair survives to
contradict anything.  Under Jordan--Wigner this is structural, not a bad
choice of coordinates: the two Majoranas at a site differ by `X` versus `Y`
against a common `Z`-tail, so they share a permutation part and their product
is killed.

*The test.*  The obstruction is the single computable invariant

```text
S = {finite F <= X : the product of the lamp images over F is diagonal},
```

a `G`-submodule of `F_2[X]` under symmetric difference.  Every block-monomial
Clifford model has `S != 0`.  If `S` contains a singleton it is everything, by
transitivity; and the augmentation kernel is the natural proper candidate, in
which case the induced map factors through `C_2 x G` and is again lamp-blind.
So a candidate model of this kind must be checked by computing `S`, and in
both structurally available cases the permutation part carries no lamp
information — meaning whatever hyperlinearity such a model witnesses is
carried entirely by the fiber unitaries, which returns the question to
`fiber-masa-free-cocycle` one level up.
