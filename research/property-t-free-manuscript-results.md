---
rg: 2
id: property-t-free-manuscript-results
kind: claim
title: Reprove the non-MF manuscript endpoints without Property T
root: true
goal: true
artifacts:
  - non_mf_groups_exist.tex
  - research/proposed-property-t-free-whitehead-proof-safe-prefix-audit.md
  - research/proposed-property-t-free-whitehead-proof-safe-prefix-route.md
  - research/finite-order-central-compression-defect-survives-mf-proof.md
  - research/polar-corner-descent-retains-relator-error-proof.md
---

**OPEN.**  Produce a replacement proof of the results advertised by
`non_mf_groups_exist.tex` in which Property `(T)` is absent from the proof,
not merely hidden behind a premise-free theorem.

The replacement must include the mathematical endpoints that remain after
removing the Kazhdan-specific intermediate language:

1. an explicit countable non-MF group, with a nontrivial element killed by
   every homomorphism to every norm matrix corona;
2. the full-MF-radical version for the binary-Leavitt group;
3. the basic MF-radical and MF-kernel-closure calculus;
4. functoriality, normal-generation saturation, full-kernel pullback, and
   universal factorization;
5. the explicit simplicity, defect, and prescribed-visible-quotient
   consequences used by the manuscript;
6. a two-generated finitely presented torsion-free acylindrically hyperbolic
   full-MF-radical group, all of whose nontrivial quotients again have full
   MF radical, with the printed Property-`(T)` clause deleted.

The final kernel-checked surface is

```text
GroupApproximation/Manuscript/OneSidedMFRadical/Unconditional.lean
```

and must have no declaration input standing for an unformalized literature
result.  Its proof dependency cone must not use a Property-`(T)` or Kazhdan
theorem.  In particular, a closed declaration obtained by instantiating
`HasKazhdanPropertyT` does **not** satisfy this claim.

The Kazhdan projection/order/transport statements in the current manuscript
are proof machinery, not endpoints to rename.  They must be removed from the
replacement argument and replaced by the finite-coordinate Property-`(T)`-free
mechanism that proves MF invisibility.

The torsion-free theorem is a second mathematical obligation.  It does not
follow from the binary-Leavitt collapse because the latter seed has torsion;
its current proof uses a normal Kazhdan subgroup at the load-bearing radical
inclusion.  The exact replacement target is
`property-t-free-torsion-free-full-mf-radical`.

## Attempts

**17 December 2026: item 6 is answered, the goal is not.** The torsion-free
group of item 6 is given by `property-t-free-torsion-free-full-mf-radical`,
which starts from the finitely presented bi-orderable group that is not MF.
That proof is not in Lean as a whole. The binary-Leavitt half,
`property-t-free-leavitt-full-mf-radical`, is open, and with it the goal. What
follows was written before.

The downstream radical calculus is already algebraic and independent of
Property `(T)`.  The load-bearing missing input is the concrete
binary-Leavitt MF collapse recorded at
`property-t-free-leavitt-full-mf-radical`, together with the independent
torsion-free input above.  Writing a theorem package whose new premises are
these open collapses would be conditional and would not settle this goal.

Two further Property-`(T)`-removal attempts are now fenced by explicit
finite-matrix calculations.

* `finite-order-central-compression-defect-survives-mf` constructs a
  three-generated MF norm-corona subgroup with a properly compressed infinite
  cyclic subgroup, an involution centralizing that subgroup, and a nontrivial
  central involutive compression defect represented by `-I`. Hence proper
  compression plus torsion, centrality, or macroscopic visibility does not
  replace the rigidity input.
* `polar-corner-descent-retains-relator-error` proves that polar correction on
  an `eta`-invariant corner changes a length-`ell` relator by at most
  `delta+ell(ell+1)eta^2/2`. A two-dimensional exact model realizes a
  quadratic leakage term. Thus a minimal-dimension descent needs a
  group-specific reconstruction which cancels inherited errors; generic
  compression and polar correction do not close the target.

Neither fence establishes that Property `(T)` is necessary for non-MF
existence. They locate two mechanisms which cannot by themselves provide the
requested proof.

The vector-energy alternative has also been tested with arbitrary fixed
polynomial right contexts. `finite-context-energy-certificate-iff-word-trivial`
proves that this entire class of universal positive-operator certificates
detects precisely words already equal to the identity in the presented
group. Its countermodel direction allows any finite collection of translated
relator tests and additive slack below two. Increasing the finite context
depth therefore cannot detect a nontrivial MF-radical element. The remaining
operator-norm estimate must supply global control; it does not follow from
these vector tests. This observation leaves the present goal open.

Passing to all context depths does not change this conclusion.
`local-context-hierarchy-converges-to-full-group-norm` proves that the
corresponding vector optimization converges to the full group C-star norm;
every nontrivial word retains squared displacement at least two. The
companion proof identifies the global operator-norm limit with the supremum
over norm-corona representations, whose word kernel is the MF radical.
The missing step is still a global collapse estimate for a specific
nontrivial word, not convergence of the vector-context hierarchy.

**Higher Kazhdan projections as a (T) substitute: dead in degree one
(2026-09-18, swarm-0917-w6-w6-ptm-break).**
`degree-one-laplacian-gap-forces-kesten-gap-in-every-model` splits the
degree-one Laplacian of any presentation complex as
`d_0 d_0^* + d_1^* d_1`.  The two halves have product zero, and
`sp(d_0 d_0^*) u 0 = sp(Delta_0) u 0`.  So a degree-one gap in any model
(Hilbert space, corona, tracial, stably finite) is a degree-zero Kesten gap
in that same model.  A maximal `p_1` exists only for Kazhdan groups, and
the reduced Li--Nowak--Pooya projections (for example `F_m`) do not
transport into corona models.  Euler relations in `K_0` reach degree-zero
corners only through `p_0` or `p_1`.  Degree `>= 2` Laplacians control only
the upper half of the next lower Laplacian and are not decided.

**At finite compression index the lamp collapse's only (T) input is one
model spectral gap (2026-09-19, swarm-0917-w19-w19-ptm-break).**
`finite-index-compression-collapse-needs-only-model-gap` proves that when
`[Lambda : s Lambda s^-1]` is finite, the torsion compression collapse of
`notes/COMPRESSION_COLLAPSE_MF_RADICAL.md` needs neither FH nor Kazhdan
finite generation.

- The rank cocycle vanishes exactly on the compressed copy `H`, so it is
  constant on the finitely many cosets of `H`.  The coset average is
  then an `H`-fixed primitive.
- The transport is `P <= sigma~(s) P sigma~(s)^*` for the Kesten
  eigenprojection `P` in the adjoint corona `B`.  Since `B` is finite,
  the two are equal.

This covers the manuscript's index-8 seed and every
`sign-free-compression-amalgam` instance.  It corrects the note's claim
that none of the three (T) uses is removable.  At finite index the
goal's lamp endpoint is therefore exactly a (T)-free proof of (MSG) along
every corona model.  Cohomological substitutes (relative FH, `H^1`
vanishing) are irrelevant there.

A sub-route dies.  Relative (T) of `(Z^2 x| SL_2(Z), Z^2)`, with the
index-4 doubling as `s`, was meant to supply (MSG).  It dies at the step
where `P_{Z^2}` should lie in `B`: a universal `N`-fixed projection forces
(T) for `N` (`universal-fixed-projection-forces-kazhdan-subgroup`).
Relative (T) leaves eigenvectors of the nontrivial characters of
`Z^2/2Z^2` unexcluded, exactly the `(Z^d, 2Z^d)` failure mode of the
note's section 7.
**Chromatic certificates overshoot to non-weak-soficity and
non-hyperlinearity (2026-09-20, swarm-0917-w20-w20-ptm-break).**
`chromatic-codes-kill-marks-in-every-bi-invariant-approximation` (direct
proof `chromatic-code-bi-invariant-pigeonhole-proof`) shows that the
pigeonhole behind the three chromatic engines uses only two things: a
bi-invariant metric and finitely many colours at each scale.  The engines are
the commutator code, the conjugacy-difference code and the Carmichael
section.

- **All radicals at once.**  A bounded-area certificate at `z` puts `z` in
  the weakly sofic, sofic, finite-field linear-sofic, hyperlinear and MF
  radicals simultaneously.  So a certificate at a nontrivial mark proves the
  open roots `non-weakly-sofic-group-exists` (Glebsky--Rivera Conjecture 4.5)
  and `non-hyperlinear-group`.
  - For the Leavitt route `property-t-free-leavitt-via-chromatic-code` this is
    recorded as two bridge routes, `non-weakly-sofic-via-leavitt-chromatic-commutator-code`
    and `nonhyperlinear-via-leavitt-chromatic-commutator-code`.
  - The same applies to the lifted-Thompson-`T` code leaf (bounty 60).
- **No MF-only certificate.**  No chromatic certificate can separate MF from
  hyperlinear, sofic or weakly sofic approximation.
- **Where certificates cannot exist.**  None exists at a mark that survives in
  some finite bi-invariant model.  In particular none exists at the sofic
  non-MF group `E`'s mark, in any finitely presented cover.
- **What stays open.**  The goal is not decided.  Chromatic routes are
  calibrated as at least as hard as both roots.  Any Kazhdan-free
  reproof that separates MF from the finite-group approximation classes must
  use a mechanism that is specific to the operator norm (not a bi-invariant
  pigeonhole).
