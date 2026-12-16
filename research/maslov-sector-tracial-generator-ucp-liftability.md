---
rg: 2
id: maslov-sector-tracial-generator-ucp-liftability
kind: claim
title: Maslov-sector homomorphisms into tracial matrix ultraproducts lift ucp on the canonical generators
distinct_from:
  sp4-mod3-twisted-fibres-have-llp: LLP lifts every ucp map to every quotient locally on every finite-dimensional operator system; this asks only for coordinate ucp representatives of homomorphisms from one Deligne twisted fibre into tracial matrix ultraproducts, on its canonical generator system.
  llp-implies-weak-ucp-stability: that is a general group-level consequence of LLP; this is the exact strictly weaker lifting assertion needed for the two nontrivial projective sectors.
---

**Update (2026-12-15).** The LLP of `A_alpha` is refuted (`sp4-mod3-twisted-fibres-fail-llp`), so the way through full LLP listed below is closed. By `maslov-generator-complete-order-model-is-llp-strength` the canonical generator system then has no lifting property, so the ways through a liftable complete-order model are closed too. The claim itself is weaker than LLP and is not refuted by this; it stays open.

Let `A_alpha = C^*(Sp_4(Z);alpha)` for a nontrivial mod-three Deligne
multiplier, and let `u_s` be its canonical unitaries for a fixed finite
generating set.  Given any star-homomorphism

```text
Theta : A_alpha -> prod_omega M_(d_n)
```

into a tracial matrix ultraproduct, prove that there are ucp maps
`phi_n:A_alpha -> M_(d_n)` such that

```text
Theta(u_s) = [(phi_n(u_s))_n]                              (TGL1)
```

for every canonical generator `s`.

This is much weaker than LLP: the codomain quotients, maps, and operator
system are all fixed to the tracial matrix/canonical-generator situation.
Nevertheless it closes the Maslov sector by
`brown-ucp-generator-lift-closes-maslov-gap`.

## Attempts

- Lift `Theta` first through the free full group C-star algebra, where chosen
  unitary representatives give exact coordinate star-homomorphisms.  The
  presentation relators vanish only in normalized 2-norm, not in operator
  norm, so the lift does not descend through the twisted presentation ideal.
  Turning this free lift into a ucp lift on the quotient generator system is
  precisely the remaining seam.
- Full LLP of `A_alpha` proves the claim, but
  `sp4-mod3-twisted-fibres-have-llp` is a stronger open problem.  A successful
  attack should use only the finite presentation and tracial 2-norm, avoiding
  arbitrary quotient algebras.
- **Generic finite complete-order models are already LLP-strength.**  The
  canonical generator system contains enough unitaries in `A_alpha`.
  `maslov-generator-complete-order-model-is-llp-strength` proves that LP of
  this one finite system forces LLP of the full twisted fibre.  Hence a
  null-quotient or ucp-retract model built from chordal/coproduct LP systems
  does not exploit the tracial restriction; it solves the stronger LLP hole.
  The direct rank-one root coproduct and every character-compatible chordal
  clique-tree model are not even completely order isomorphic to the Maslov
  system: their C-star envelopes have characters, while the nontrivial
  Deligne fibre has none.  A surviving finite quotient must therefore use a
  genuinely non-null positive kernel and a proof specialized to tracial
  homomorphisms.
- Property (T) alone cannot correct arbitrary Choi/linear lifts to ucp lifts:
  `property-t-alone-cannot-correct-tracial-choi-lifts` applies such a
  hypothetical correction to Thom's hyperlinear Kazhdan group without the
  factorization property.  Any correction here must use the Deligne
  multiplier or symplectic arithmetic, not only a Kazhdan pair.
- **Chordal positivity lifts, but the root cycle is flat.**  On any finite
  root chart whose partial operator-matrix pattern is chordal,
  `chordal-partial-positive-operator-matrices-lift` lifts clique-wise
  positivity through the matrix-product quotient.  However
  `c2-root-commuting-cycle-is-maslov-trivial` proves that the canonical map
  from the **entire** nonchordal root graph product lifts through the Deligne
  cover.  Thus its unique induced four-cycle cannot carry the missing scalar,
  and `c2-root-chart-maslov-holonomy-gap` is refuted.
- **The surviving support is noncommutative.**  Kassel's explicit `C2`
  presentation locates the central generator at the rank-one Weyl word
  `w_gamma^4`; comparing its two long-root realizations uses the
  noncommuting Chevalley relations.  A positive prefix-cycle for that word is
  available only after one has lifted positivity across those nonlinear
  relations.  Supplying such a global positive kernel is the present ucp
  lifting claim itself, not a consequence of chordal abelian lifting.
- **Two rank-one charts still do not suffice.**  Replacing the commuting-root
  triangles by the two long-root `SL2(Z)` covers does not repair the route.
  `long-root-central-product-has-exact-maslov-models` constructs exact
  finite-dimensional representations of their central product in both
  nontrivial central sectors.  Hence even perfect factorwise rounding,
  cyclic-overlap matching, and cross-commutation leave `z` nontrivial at
  zero defect.  The missing positive kernel must already encode mixed
  noncommuting `C2` Chevalley relations; producing it remains this global ucp
  lifting problem.
- **The first mixed scalar cell is now explicit, but determinant-blind.**
  `kassel-four-cell-is-minimal-determinant-holonomy` shows that (2.4),
  (2.5), (2.6), and (2.12) are the support-minimal determinant certificate
  for `w_beta^4`; every deleted face has an exact scalar `omega` model.
  In matrices the certificate says only `det(w_beta^4)=1`, allowing
  `omega I_d` whenever `3|d`, and determinant is not uniformly continuous
  in normalized HS norm.  Hence even the correctly located mixed cell still
  needs the common positive kernel demanded here.
- **The minimal four-cell has an exact matrix escape.**
  `kassel-four-cell-has-exact-omega-model` tensors a four-point permutation
  transport packet with a six-clock scalar commutator, satisfying (2.4),
  (2.5), (2.6), and (2.12) exactly while `w_beta^4=omega I_24`.  Thus even
  the complete support-minimal determinant cell cannot supply the positive
  kernel.  A further relation must couple those two tensor factors.
- **The first coupling pair is (2.7)--(2.8), on the explicit packet.**
  `kassel-27-28-charge-the-explicit-omega-packet` shows that either face
  extends separately, while together their squared defect is at least
  `2/5` after freezing the 24-dimensional omega packet.  This is the desired
  clock/permutation coupling mechanism in one exact local model.  Promoting
  it from that packet to every nontrivial marked tuple remains the global
  positive-kernel/lifting step.
- **The (2.7)--(2.8) collision retunes away.**
  `kassel-through-28-has-retuned-omega-model` replaces the four-point packet
  by permutations admitting a conjugator in the `x_alpha` commutant and
  gauges `nu^(-1)ZX` back to `X`.  All of (2.4)--(2.8) and (2.12) then hold
  exactly with `w_beta^4=omega I_24`.  The next face charging this packet is
  (2.9), whose defect is one; universality is again unproved.
- **The first (2.9) retunings are fenced, but not universally.**
  `kassel-29-defeats-scalar-and-single-clock-retunings` identifies the
  omitted-relator anomaly `Delta_9` with
  `w_beta^4=Delta_9^(-2)` throughout the tensor category of the retuned
  packet.  Keeping the scalar negative long root kills the mark immediately,
  while a single cyclic Weyl middle-root clock forces `3r=-1` modulo a
  multiple of three.  Noncyclic packets and non-scalar negative-long-root
  models remain outside this fence.
- **Through (2.9), order three survives but scalarity does not.**
  `kassel-through-29-has-noncentral-order-three-model` gives an exact `S5`
  tuple with `w_beta^4` a 3-cycle, so no ordinary group identity on these
  relations kills the mark. Its eigenspaces are not invariant, and
  `exceptional-3s6-cannot-carry-one-rootwise-omega-sector` shows that the
  exceptional finite triple extension only swaps the two nontrivial sectors
  under root transvections. The remaining issue is promotion from
  noncentral order three to one invariant scalar sector.
- **The `S5` orbit route stops first at (2.10).**
  `kassel-210-is-first-s5-order-three-seam` computes the next failure and
  proves that any honest `S5` representation making the marked 3-cycle
  scalar kills all of `A5`, hence kills the mark. An exact degree-five
  enumeration finds no order-three survivor through (2.10). This is a sharp
  finite-model seam, but not yet a dimension-independent matrix gap.
- **Abstractly, (2.10) is the first Weyl centralization step.**
  `kassel-210-forces-long-weyl-quarter-turn` proves directly that the
  long-root Weyl word sends `x_alpha` to `x_(alpha+beta)^(-1)`, sends
  `x_(alpha+beta)` to `x_alpha`, and fixes `x_(2alpha+beta)`. Hence its
  fourth power centralizes those three roots, with a bounded-word HS
  perturbation estimate. The uncontrolled directions are now precisely
  `x_beta` and `x_(-beta)`.
- **The last centralizer interface is the rank-one braid.**
  `kassel-rank-one-braid-closes-central-mark` rewrites Kassel Lemma 2.2 as
  `bB^(-1)b=B^(-1)bB^(-1)`. Its defect controls the commutators of `w^4`
  with `b,B` by a dimension-free factor four. Together with the quarter-turn
  and symmetric negative-root identities, this makes the marked word
  approximately central on all generators. But the Maslov sector already
  has exact scalar centrality, so Deligne finite-dimensional invisibility
  still needs the present ucp/stability input to yield a defect floor.
- **Fixed root-word positivity stops at an affine/cone intersection.**
  `fixed-chevalley-prefix-grams-give-only-tracial-positivity` linearizes the
  quarter-turn and braid derivations on any fixed prefix atlas.  The resulting
  Gram matrix is exactly positive and is `o(1)` in normalized HS distance
  from the affine space imposing repeated root labels.  What is not implied
  is a nearby matrix in the literal intersection of that affine space with
  the positive cone, coherently at matrix levels growing with the coordinate
  dimension.  Positive-part clipping breaks label consistency, and averaging
  separately over cyclic root subgroups is circular: simultaneous invariance
  under all of them is already the desired global positive-definite kernel.
  In fact the ultraproduct homomorphism automatically passes every fixed
  amplification-level Choi test modulo `o(1)` normalized HS error.  Hence a
  failure of ucp liftability can only be witnessed at amplification levels
  escaping to infinity with the coordinate dimension; no finite root atlas
  alone can detect it.
- **The braid label space is not an averaging fixed space.**
  `braid-prefix-label-space-has-no-ucp-expectation` tests the proposed
  finite-action repair on the support-minimal six-prefix braid cell.  The
  repeated-label space contains all diagonal units, so any ucp projection
  onto it would be a diagonal-bimodule Schur multiplier; fixing the sum of
  the three `x` edges would then fix each edge separately, outside the
  repeated-label space.  The orthogonal averaging projection is explicitly
  nonpositive on one rational rank-one matrix.  Thus no finite permutation,
  unitary fixed-point, or ucp conditional-expectation averaging repairs even
  the braid face; a microstate-dependent nonlinear positivity correction is
  required.
- **Character rigidity fixes the only trace profiles that need lifting.**
  `deligne-maslov-sector-traces-are-central-regular` applies the arbitrary-
  center theorem of Dogon--Glasner--Gorfine--Hanany--Levit to `E_3`.
  Finite-dimensional invisibility removes the finite-dimensional characters,
  so every nontrivial-sector trace is a mixture of the two central-regular
  traces, and each full central-character summand has unique trace.  Thus a
  hypothetical `Theta` is already trace-preserving after the residual central
  cut.  The missing step is not trace selection but promotion from Connes
  embeddability of that fixed trace to an amenable/ucp lift.
- **Even one diverging sequence of finite-order positive lifts is automatic.**
  `maslov-central-regular-lifts-have-diverging-positive-order` applies the
  universal finite-`k` lifting theorem and a diagonal selection in the
  tracial quotient.  Every `Theta|S_alpha` has coordinate representatives
  which are unital `k_n`-positive for some `k_n->_omega infinity` and whose
  scalar traces converge to the central-regular trace.  Thus no fixed
  amplification level, even combined with the exact trace classification,
  can detect the obstruction.  Common amplification preserves all normalized
  trace/HS data and the exact finite positivity order while making its ratio
  to the matrix dimension arbitrarily small.  A surviving argument must be
  genuinely arithmetic: either dimension-scale positivity or a direct
  amplification-stable complete-positivity theorem.
- **Trace uniqueness does not supply the coordinate-scale upgrade.**
  `vanishing-corner-reduction-maps-defeat-tracial-cp-upgrade` gives explicit
  unital trace-preserving maps on full matrix factors which are `k_n`-positive
  with `k_n->infinity`, are `o(1)` in normalized `2`-norm from the identity on
  every fixed block-diagonal arithmetic tuple, but fail positivity at level
  `k_n+1`.  The bad Schmidt-rank witness lives on a vanishing corner, so the
  unique central-regular trace and all bounded root-word moments miss it.
  Therefore character rigidity cannot by itself upgrade the lifts to ucp.
  The remaining arithmetic theorem must make every escaping Choi witness
  intersect the fixed root/Weyl operator system.
- **Strict Gram regularization has no generic normalized-HS error bound.**
  `strict-psd-regularization-has-no-uniform-hs-affine-error-bound` gives
  bounded diagonal `H_d >= I` at affine distance `2/sqrt(d)` but distance one
  from the positive-affine intersection, even when `H_d` is obtained by
  mixing with the exact Slater point `I` at any fixed positive weight.
  Therefore mixing with a regular delta kernel and projecting requires a new
  arithmetic uniform cone-angle theorem; strict positivity alone is not the
  missing liftability mechanism.
- **The escaping witness must occupy positive-mass supercritical range
  blocks.**  `finite-range-block-mass-upgrades-diverging-positivity-to-ucp`
  applies the codomain Smith lemma to the concrete algebra generated by a
  diverging-order positive lift.  Every irreducible range block of degree at
  most `k_n` is already completely positive.  Blocks above `k_n` can be
  overwritten by a state at normalized-HS cost at most twice the square root
  of their total trace mass.  Therefore liftability follows if that mass
  vanishes.  This criterion is invariant under common amplification and
  defeats the vanishing-corner reduction-map obstruction.  The Maslov seam
  is now the arithmetic claim
  `maslov-diverging-positive-lifts-have-vanishing-high-degree-mass`: Kassel's
  root/Weyl relations must prevent irreducible degree greater than the
  available positivity order on a positive fraction of coordinate trace.
