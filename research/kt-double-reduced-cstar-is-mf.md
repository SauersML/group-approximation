---
rg: 2
id: kt-double-reduced-cstar-is-mf
kind: claim
title: The reduced C-star algebra of the q=2 Kun--Thom double is MF
refuted_by:
  - kt-double-reduced-cstar-is-not-mf
distinct_from:
  reduced-amalgam-canonical-trace-is-mf: that asks for an MF trace on the full group C-star algebra without asymptotic isometry; this asks for a faithful norm-corona embedding of the reduced group C-star algebra, after which the trace is selected automatically by uniqueness.
  symmetric-double-weak-mf: that embeds the abstract group, and in the proof a full auxiliary symmetric amalgam, into a norm matrix corona; neither conclusion says that the regular representation norm is approximated.
  kt-double-mixed-word-trace-selection: that is equivalent to hyperlinearity and controls normalized Hilbert--Schmidt moments only; reduced C-star MF additionally controls operator norms of every group-ring element.
  kt-strong-nielsen-covariant-microstates: that is the equivalent concrete strong-covariance package after splitting the free fold kernel; this is the intrinsic reduced-C-star formulation.
artifacts:
  - notes/UNIQUE_TRACE_KUN_THOM_DOUBLE.md
  - research/artifacts/kt-double-mf-trace-literature-audit-2026-08-30.md
---

**REFUTED** by `kt-double-reduced-cstar-is-not-mf`, as the header of this page already records; see there for how far that proof has been checked. (Status line added 2026-12-16; what follows was written while this was open.)

**OPEN.**  For the explicit Kun--Thom pair over `F_2`, put

```text
Gamma < G,                 D=G *_Gamma G.
```

Prove that `C*_r(D)` embeds into a norm matrix corona.

**2026-09-20 conditional opposite branch.** The matching negative statement
for q=2 and all r,d>=3 is `kt-double-reduced-cstar-is-not-mf`. It uses
nonhyperlinearity of the double plus the unique-trace input, not a claim
about abstract-group weak MF. The analytic prerequisite is Jihao Liu,
[*Nonhyperlinear groups exist*](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf),
Theorem 1.2/6.7, through the attributed Thom/Kun–Thom normalization and lamp
chain. This negative statement remains OPEN pending the analytic review;
the refutation edge is therefore conditional, not a current verdict.

The target is stronger than hyperlinearity of `D`.  Its value is that the
reduced algebra has a unique tracial state.  This input is now named and
established in the graph: `kt-q2-double-has-trivial-amenable-radical` proves
the Bass--Serre calculation, and
`kt-q2-double-reduced-algebra-has-unique-trace` applies the BKKO theorem.
Consequently any MF embedding of this reduced algebra automatically induces
the canonical trace in a tracial matrix ultraproduct and makes `D`
hyperlinear.

This is not supplied by residual finiteness of `G` or by Shulman's symmetric
full-amalgam theorem.  In particular, MF passes to C-star subalgebras, so the
claim already requires

```text
C*_r(G) is MF.                                             (KRC1)
```

Residual finiteness supplies group-level norm-corona separation and an MF
completion carrying an abstract regular trace; it does not supply `(KRC1)`.
The concrete profinite regular completion used in
`symmetric-double-weak-mf-proof` fails to factor through `C*_r(G)` by
`kt-shulman-profinite-vertex-model-is-nontempered`.

The maximal completion cannot be used as an intermediate either.
`kt-full-double-cstar-is-not-mf` proves that `C*(D)` itself is not MF: the
strict Kazhdan compressor already gives a proper isometry there.  This is
fully compatible with the present target, because that compression
obstruction disappears in the regular quotient, whose canonical trace is
faithful.  Thus the reduced problem remains open, but every positive model
must be native to the reduced norm rather than descended from either the
profinite auxiliary completion or an MF embedding of `C*(D)`.

The remaining relative-microstate architecture is quantitatively constrained
by `kt-return-expectation-pays-one-full-edge-principal-angle`.  For the fixed
compressor return `h=t^(-1) gamma t outside Gamma`, vanishing of the matrix
edge expectation forces the aggregate forward covariance leakage of
`C*(phi_n(Gamma))` under `phi_n(t)` to have liminf at least one.  If an edge
word basis has Gram lower bound `lambda_n`, word lengths `ell_(i,n)`, and
actor covariance defect at most `epsilon_n`, this requires

```text
lambda_n^(-1) epsilon_n^2 sum_i ell_(i,n)^2 >= 1-o(1).  (KRC2)
```

Thus the positive model cannot be a uniformly conditioned exactification of
the vertex inclusion.  It must use genuinely approximate coordinates whose
vanishing pointwise defect is amplified by growing word complexity or a
degenerating moving edge Gram matrix.  The latter escape is real even for
exact canonical-character vertex sequences:
`kt-kazhdan-edge-grams-are-conditioned-only-at-fixed-radius` constructs
moving edge words with arbitrarily small Gram eigenvalue.  Property `(T)`
controls every fixed window but supplies no uniform conditioning at the
moving radius required here.

The infinite index of the actual compressor strengthens this from a
one-direction obstruction to a divergent-capacity requirement.
`kt-infinite-index-returns-force-divergent-edge-leakage` proves that any
relative vertex microstates realizing the canonical edge expectation must
satisfy

```text
||(1-E_(B_n))Ad(phi_n(t))E_(B_n)||_HS^2 -> infinity,    (KRC3)
```

and hence the left side of `(KRC2)` must diverge rather than merely stay
above one.  The positive construction must therefore create unboundedly many
moving edge directions on which pointwise-small covariance errors aggregate.

The unnormalized divergence cannot by itself be opposed to the full actor.
`vanishing-weight-block-carries-full-actor-edge-leakage` constructs canonical
approximate tables of the actual full Kazhdan actor, including its strict
compressor, in which all of the divergent leakage sits on a vanishing
physical-trace summand.  The dominant exact finite-image summand makes every
exterior-return expectation tend to one, so this is not a reduced relative
model.  It proves that the next positive or negative step must control the
**joint distribution** of return-expectation loss and leakage across physical
trace sectors; aggregate leakage plus actor relations alone is padding-blind.

The reduced exterior-return hypothesis does recover one padding-stable
physical carrier.  `exterior-return-loss-has-quarter-trace-support` shows that
the off-edge component of a fixed vanished return has normalized `L2` norm
tending to one and right support of trace at least `1/4-o(1)`.  Thus the
vanishing-weight escape above is unavailable after `(KRC3)` is coupled back to
one fixed return.  What remains is not positive trace but **invariance**: this
support need not reduce the edge algebra or the actor packet.

A fixed Kazhdan-weighted residual ledger cannot supply that invariance by a
tracial spectral-gap argument alone.
`fixed-summable-kazhdan-residual-square-functions-vanish` proves that every
fixed summable square function of pointwise actor defects tends to zero by
dominated convergence, even when indexed by the expanding Schreier graph
`Gamma/(t Gamma t^(-1))`; moreover the exact regular tracial model has zero
return expectation, zero actor defect, and the same Schreier gap.  Any
successful propagation must therefore use a finite-matrix-only ingredient:
moving-radius/nonsummable control plus a presentation mechanism, one fixed
multiscale checksum, or authentication of the quarter-trace support as a
common reducing carrier.

There is now an exact group-level coordinate form for the positive problem.
`kt-double-is-nielsen-semidirect-product` computes

```text
D=F({b_x:x in G/Gamma-{Gamma}}) semidirect G,
g b_x g^(-1)=b_(gx)b_(gGamma)^(-1).                     (KRC4)
```

The two routes through `kt-strong-nielsen-covariant-microstates` prove that
the present claim is equivalent to operator-norm strong microstates for this
one affine Nielsen action.  This is sharper than asking for unspecified
relative models: it gives the complete finite-stage data and the exact norm
test `(SNM2)--(SNM6)`.

The exact-action specialization is ruled out maximally.
`kt-nielsen-models-have-maximal-exact-rounding-gap` proves that every strong
package is at operator-norm distance tending to `2` on one fixed free
generator from every exact finite-dimensional equivariant model.  Thus
current strong-crossed-product theorems whose input is an exact finite-stage
action cannot close the node.  A positive construction must make the actor
and covariance laws genuinely approximate before passing to the norm
corona; a negative proof must show that this asymptotic escape cannot carry
the regular norms.
