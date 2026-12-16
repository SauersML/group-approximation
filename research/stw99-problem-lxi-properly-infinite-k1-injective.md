---
rg: 2
id: stw99-problem-lxi-properly-infinite-k1-injective
kind: claim
title: Properly infinite unital C*-algebras are K1-injective (STW Problem LXI, Blanchard-Rohde-Rordam)
root: true
artifacts:
  - research/artifacts/stw99-k1-kk-cluster-2026-08-30.md
  - research/artifacts/stw61-blanchard-preprint-firewall-2026-08-30.md
  - research/artifacts/stw61-free-envelope-compression-attack-2026-09-05.md
  - research/artifacts/stw61-mixed-corner-rotation-obstruction-2026-09-05.md
  - research/artifacts/stw61-alternating-conjugate-shift-obstruction-2026-09-05.md
  - research/artifacts/stw61-functional-letter-flip-obstruction-2026-09-05.md
  - research/artifacts/stw61-projective-finite-representation-obstruction-2026-09-05.md
  - research/artifacts/stw61-projective-mf-coefficient-obstruction-2026-09-05.md
  - research/artifacts/stw61-toeplitz-defect-bell-shift-test-2026-09-05.md
  - research/artifacts/stw61-mixed-semicircular-defect-complete-obstruction-2026-09-05.md
  - research/artifacts/stw61-circle-and-properly-infinite-coefficient-fock-obstruction-2026-09-05.md
  - research/artifacts/stw61-finite-rank-side-threshold-obstruction-2026-09-05.md
  - research/artifacts/stw61-four-compression-calkin-continuity-obstruction-2026-09-05.md
  - research/artifacts/lxi-dd-toeplitz-proper-infiniteness-2026-09-12.md
  - research/artifacts/lxi-uniform-unitary-length-reformulation-2026-09-12.md
  - research/artifacts/lxi-o2-multiplier-reduction-2026-09-12.md
  - research/artifacts/lxi-halving-homotopy-and-extensions-2026-09-12.md
refuted_by:
  - properly-infinite-unital-algebra-not-k1-injective-exists
  - some-properly-infinite-algebra-is-not-k1-injective
---

**REFUTED (2026-12-16)** by `some-properly-infinite-algebra-is-not-k1-injective`. The answer is no, by Alexander G. Ravnanger, Mikael Rørdam and Ryo Toyota, [*Proper infiniteness does not imply K_1-injectivity*](https://arxiv.org/abs/2612.11305), arXiv 2612.11305, 7 December 2026, Theorem 1.1 and Corollary 3.4: `O_∞ * O_∞` is properly infinite and not `K_1`-injective. **What this changes for us:** The partial results below stand. Blanchard's note of 2016 does not prove this, for the reason given below, but what it announced is true: a counterexample exists. What follows was written before we knew this.

**Problem LXI of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(Blanchard--Rohde--Rordam; implicitly Rordam's Crelle hypotheses;
Kirchberg's squeezing property was invented for it).  Are all properly
infinite unital C\*-algebras `K_1`-injective?  BRR reduce it to the
single algebra `O_∞ * O_∞` (full unital free product); properly
infinite algebras are always `K_1`-surjective (Cuntz).

## Literature false-positive firewall

Blanchard's arXiv:1606.04773v1 advertises
`T_2 *_[C] T_2` as a properly infinite non-`K_1`-injective algebra.  It does
not close this root. Proposition 2(5), Step 2 invokes a retraction
from a crossed product to its coefficient algebra by sending the
implementing unitary to 1. Covariance would force its nontrivial
dilation automorphism to be the identity. The attached firewall
records this exact obstruction and also corrects its earlier
overly broad criticism of the finite-stage passage in Step 1:
non-nullness of the same compatible witness at every stage would
suffice for non-nullness in the limit. STW v2 continues to state
LXI as open.

Blanchard's arXiv:1312.7722v7 and 1507.02535v1 abstracts assert
that separable continuous C(X)-algebras with properly infinite
fibres are properly infinite whenever X is finite-dimensional.
The bodies prove only matrix proper infiniteness (Proposition
3.1(2)). Their Corollary 3.3 shows that the assertion for one
continuous C([0,1])-algebra is equivalent to K1-injectivity of
`T_2 *_C T_2`, so the abstract claim would decide LXI. It is not
imported (artifact `lxi-dd-toeplitz-proper-infiniteness-2026-09-12`,
section 6).

## Attempts

Lane `ex-k1-properly-infinite` (2026-09-12) added the following results.

First, `properly-infinite-unstable-length-uniformly-bounded` and
its two routes make LXI equivalent to a uniform
exponential-length bound
`cel_A(u) <= F(cel_{M_2(A)}(diag(u,1)))`. Via the sequence algebra,
a counterexample can be assembled from K1-injective properly
infinite algebras whose unstable length diverges.

Second, `dd-toeplitz-algebra-is-properly-infinite` answers
Blanchard's Question 5.4. His explicit Pimsner--Toeplitz fields
of `O_∞` over the Hilbert cube, proposed as test cases for BRR
5.5(ii), are properly infinite. The Dixmier--Douady obstruction
has codimension one in `E` and disappears in `E ⊗ E`.

Third, `o2-multiplier-extension-k1-injective-iff-unitization`
changes the arena for detection. Let `I` be non-unital with a
unital `O_2` in `M(I)`. Then `C*(I, O_2)` is properly infinite, and
it is K1-injective iff `Ĩ` is. So a stably finite `I` whose
unitization fails K1-injectivity refutes LXI (route
`lxi-negation-from-o2-multiplier-ideal` into the negation claim
`properly-infinite-unital-algebra-not-k1-injective-exists`). The
self-similarity kills Euler-class protection of witnesses over
commutative stages
(`euler-class-protection-fails-for-o2-self-similar-modules`), so the
LIX parity and Toms's spin-bordism mechanisms cannot be reused
there.

Fourth, `k1-injectivity-extends-over-properly-infinite-quotients`
excludes extensions of K1-injective properly infinite algebras by
ideals with K1-injective unitization.
`trivial-unit-class-lxi-iff-universal-halving-homotopy` shows that
K1-injectivity of every properly infinite algebra with `[1] = 0` is
equivalent to K1-injectivity of `O_2 * O_2 ≅ O_2 * C(T)`, and to the
single homotopy `z ~_h s_1 z s_1^* + s_2 s_2^*`. That homotopy is the
open claim `o2-free-circle-halving-homotopy`.

Lane `ex2-k1-defect-ideal` (2026-09-13) added the following.

First, `o2-quotient-extension-ideal-k1-injective-iff-algebra`. Let
`0 -> I -> B -> Q -> 0` be an extension whose quotient Q is O_2, or
more generally any unital, Z-stable, properly infinite algebra with
`K_0(Q) = 0`. Then `I~` is K1-injective iff B is. Loops in `U(Q)` lift
through exponentials. No Cuntz pair in `M(I)` is needed.

Second, this gives one-ideal forms of LXI. Let `I_c = ker(T_2 * T_2 ->
O_2 ⊗ C(T))` and `I_f = ker(T_2 * T_2 -> O_2)`, and let J be the ideal
generated by the Toeplitz defect `iota_1(p_3)`. Then `J ⊆ I_c ⊆ I_f`,
and LXI holds iff `U(I_c~)` is connected, iff `U(I_f~)` is connected
(Blanchard 0804.4624v13, Proposition 4.2, read in the PDF).

Third, `toeplitz-defect-ideal-connected-iff-extension-k1-injective`
shows that `U(J~)` is connected iff `J + iota_1(T_2)` is K1-injective.
So LXI forces `U(J~)` to be connected, and LXI is equivalent to the
halving homotopy together with connectivity of `U(J~)`. A non-null
unitary in `J~` therefore refutes LXI. The remaining problem is a unit
axiom: `u ~_h SuS^* + (1 - SS^*)` in `U(1+J)` for `S = iota_1(s_2)`.
No halving hypothesis is needed for this form
(`defect-ideal-connected-iff-one-isometry-unit-axiom`). Absorbing
projections are ruled out by the O_3 quotient
(`toeplitz-defect-ideal-absorbers-have-nonfull-complement`). The
commutator form is `toeplitz-defect-ideal-almost-commuting-projection-axiom`.

Fourth, `nonzero-fibre-projection-full-under-weak-omega-comparison`
covers commutative witnesses. Over a base where `Cu(C(X))` has weak
ω-comparison, properly infinite projections in `M(C(X) ⊗ K)` with
nonzero fibres are full (Ortega--Perera--Rørdam 0903.2917v4,
Propositions 4.5 and 4.8). So commutative witness ideals `K(E)`, and
commutative detectors of `J~` with compact defect, need a counterexample
to the open claim `properly-infinite-nonzero-fibre-projection-is-full`
over a base such as `∏ S²`.

The free-envelope candidate `A_LIX * T2` has a stably null witness,
but its non-nullness remains unproved. The attached compression notes
exclude ordinary properly infinite tensor factors and several explicit
families of candidate contraction projections. The shift obstruction
proves `||[v,w p w*]||=1` for every finite alternating product of integer
powers of v and arbitrary Toeplitz-factor unitaries, and every nontrivial
Toeplitz projection p. General mixed unitaries remain outside this result.
The two-site flip argument further permits arbitrary repeated powers
of one continuous unitary function f(v), and any family sharing a
compatible antipodal pair. Independent functions without such a pair
are not covered by that proof.
The stronger theorem `stw61-finite-representation-maximal-commutator`
handles every mixed unitary over any coefficient subalgebra admitting
a finite-dimensional representation that detects both sides of the
projection. This includes every two-projection coefficient algebra.
It does not provide such a representation for the full Toeplitz algebra.
The extension `stw61-mf-coefficient-maximal-commutator` proves the
same exact norm-one obstruction for every mixed unitary over MF
coefficients, including UHF coefficients with no finite-dimensional
representations. More generally, a matrix-quotient homomorphism
detecting both complementary projections suffices. Genuine coordinate
unitary lifts and projective-space tests establish the quotient norm.
The full Toeplitz algebra admits no such unital homomorphism, so
the unrestricted properly infinite coefficient case remains open.
An explicit mixed Bell conjugate now tests that remaining setting:
its commutator norm is one in the universal free product and the
Toeplitz shift representation, but is `sqrt(3)/2` in the Cuntz
shift quotient. The conjugating unitary is constructed in the
original free product, including every Toeplitz defect term.
This shows exactly why a strict estimate in that properly infinite
quotient cannot establish the universal strict-commutator criterion.

The internally reviewed theorem
`stw61-mixed-semicircular-maximal-commutator` now gives a distinct
full-Toeplitz obstruction: with `h_i=z s_i+s_i* z*`, every unitary
in `H=C*(1,h_1,h_2)` satisfies `||[z,WpW*]||=1`. A left-right
Fock representation keeps the Toeplitz defect nonzero and supplies
the exact lower bound. For every nonzero real t, the explicit
conjugate `q_t=exp(i t h_1)p exp(-i t h_1)` lies in no proper
coefficient corner or scalar functional translate of one, and
meets the defect and both generating ranges nontrivially. Thus
this family escapes the previous fixed-corner hypothesis while
still failing the strict BRR criterion. The theorem does not
assert that H is the whole free product; arbitrary full-Toeplitz
mixed unitaries remain outside its scope, and LXI remains open.

The extension
`stw61-circle-properly-infinite-coefficient-maximal-commutator`
permits every unitary in
`K=C*(1,z,s_2s_1,s_2s_2,zs_1+s_1*z*)`. This includes arbitrary
products and unitary functional calculus using circle functions,
the mixed self-adjoint element, and a faithful unital properly
infinite `T2` coefficient copy generated by `s_2s_1,s_2s_2`.
Every resulting conjugate of `p=s_1s_1*` still has commutator
norm one. The proof transports a ternary Fock test through a
faithful prefix-code inclusion; it does not assume that the
test representation extends to the original Toeplitz factor.
The missing coefficient is quantitative: `dist(p,K)=1/2`.
Thus K is provably proper, arbitrary additional p-dependent
mixed unitaries remain untreated, and LXI stays open.

The internally reviewed theorem
`stw61-finite-rank-side-maximal-commutator` removes the unitary
restriction whenever a unital coefficient representation on an
infinite-dimensional separable Hilbert space sends p or 1-p
to nonzero finite rank. A moving diffuse spectral threshold
forces a zero eigenvalue in the finite compression, giving
norm one for every mixed unitary. This treats the entire
classical Toeplitz coefficient algebra, including the
distinguished range projection: all `W in U(C*(z,s_1))` are
covered. It also treats every unitary of the full `C(S1)*T2`
for the defect `e=1-s_1s_1*-s_2s_2*`. That defect is nonfull,
so this is not the BRR projection pair. For `p=s_1s_1*`, both
represented sides must be infinite-dimensional when the
whole T2 is represented unitally. The simultaneous full-T2
coefficient case for that p remains open, as does LXI.

The method obstruction
`stw61-four-compression-calkin-continuity-no-go` shows why one
direct Fredholm upgrade cannot be uniform. In a fixed T2
representation with compact defect, four explicit coefficient
rotations of p recover all matrix corners of a common
self-adjoint-unitary threshold path from +I to -I. Their
compressions cannot all be norm continuous modulo compacts:
that would reconstruct an impossible norm-continuous Calkin
projection path from 1 to 0. This is a proved obstruction to
that continuity premise, not a refutation of universal maximal
commutator norm. W-dependent paths, varying representations,
and other index methods remain possible; LXI stays open.

* Szabo's January 2026 solution of KK-uniqueness
  (`stw99-problem-lxii-kk-uniqueness`) went AROUND this problem
  (Cuntz--Higson multiplier-algebra features), and STW note it does
  not touch LXI — so LXI is now decoupled from its main classical
  application and stands as pure non-stable K-theory.
* The `O_∞ * O_∞` reduction makes it a free-probability/K-theory
  hybrid: a unitary `u` in the free product, trivial in `K_1`
  (= trivial in each factor since `K_1(O_∞ * O_∞) = 0`), must be
  connected to `1`.  The free-product unitary group deformation
  technology (Brown--Dykema-type standard form arguments, and the
  homotopy analysis of `U(A*B)` by Thomsen) handles REDUCED free
  products with faithful states; `O_∞` has no trace, which is exactly
  why nothing transfers — the recorded gap is a homotopy analogue of
  Avitzour freeness for state-free full products.  Kirchberg's
  squeezing property is the only structural attack on record and its
  status for `O_∞ * O_∞` is open.
