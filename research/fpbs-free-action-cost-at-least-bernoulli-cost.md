---
rg: 2
id: fpbs-free-action-cost-at-least-bernoulli-cost
kind: claim
title: Every free action of a finitely generated group has cost at least its Bernoulli cost
refuted_by:
  - fpbs-rank-100-amalgam-has-no-fixed-price
artifacts:
  - research/artifacts/fpbs/docs/isoperimetric-test-descent.md
  - research/artifacts/fpbs/docs/relative-cycle-iteration.md
  - research/artifacts/fpbs/docs/relative-cycle-exchange.md
  - research/artifacts/fpbs/docs/fixed-price-conditional-traffic.md
  - research/artifacts/fpbs/docs/fixed-price-reuse-localization.md
  - research/artifacts/fpbs/responses/55_0909-215618.md
---

**REFUTED (2026-12-15)** by `fpbs-rank-100-amalgam-has-no-fixed-price`: that finitely generated group has a free action of cost below its Bernoulli cost. The text below was written while this was open.

**Statement (false).** For every infinite finitely generated group, every free p.m.p. action a and a nontrivial Bernoulli shift b, prove C(a) >= C(b). With Abert-Weiss maximality, which supplies C(a) <= C(b), this is the missing half of fixed price in the finitely generated case. The comparison has already been sharpened to C(a x b) = C(a) <= C(b), so the whole question is the projection a x b -> b, which forgets the entire a-process.

## Attempts

Descend isoperimetric boundary tests. The written proof of
`fpbs-pulled-back-graphing-isoperimetry` removes all source
information from symmetric-vertex tests for a fixed bounded-degree
graphing pulled back from an ergodic base. It uses averaging of
finite-set kernels and approximate measurable edge coloring.
The remaining distinction is the infimum over pulled-back graphings
versus the infimum over all source-dependent graphings. By the
Pichot--Vassout cost identity their difference is exactly twice
the possible cost gap. The test-descent theorem does not remove
this distinction or prove the reverse comparison.

Descend only the relative cycle surplus. The established
`fpbs-relative-cycle-operator-descent` gives a base positive contraction
K of exact trace c(H)-c(Phi) for a source generating graphing Phi inside
the lifted base graphing H. But
`fpbs-relative-cycle-dpp-disconnects` proves that determinantal deletion
using K can disconnect even for a Bernoulli base and a finite extension
with a source treeing. The relative-exchange artifact, Sections 2--3,
constructs this example and a successful alternative using connected
finite cyclic blocks with a tree quotient. Section 4 states the actual
deletion-minus-repair bill still needed in general. That bill is not
proved by its operator trace; no new premise is introduced just to
rename this comparison.

Impose common finite blocks before exchanging edges. The established
`fpbs-finite-block-forest-cost-normal-form` permits any prescribed
finite-block forest on the base and its lift on the source to be
included at arbitrarily small cost excess. This removes a special
finite-group hypothesis from the preparation step. It does not solve
the connector comparison: Section 5 of the relative-exchange artifact
proves D=q D_A for the original and normalized restricted cost gaps.
Making the block transversal small without a new estimate on D_A
therefore retains the entire possible gap.

Localize the relative cycle operator in those blocks. Section 6 proves
the bound C(X)<=c(Phi)+(1+2d M^2)Tr(P_out K) by replacing every block
interior by a tree and retaining crossing edges. The conditional route
`fpbs-bernoulli-lower-bound-from-block-localization` uses the new open
`fpbs-relative-cycle-block-localization` to make this explicit error
vanish. It preserves connectivity, but its localization premise is
not supplied by the finite-block normal form or the trace identity.

Cancel parallel bridges before measuring the error. The established
`fpbs-relative-cycle-retraction-rounding` gives
C(X)<=c(Phi)+Tr(R K R^*) for a bounded path replacement onto a
connected retained graphing. Block trees with one bridge per adjacent
pair give such a replacement. Section 7 makes this residual exactly
zero on the F_r x C_M certificate whose weighted boundary is bounded
away from zero. It subsumes the earlier rounding estimate, but no
construction making its residual vanish for arbitrary factors is
proved. Quotient cycles and possible amplification of chain norms
still need control.

Iterate the connected exchanges with a valid operator invariant.
`fpbs-cycle-retraction-contractive-transport` replaces R K R-star,
which may exceed the identity, by a positive contraction on the
retained cycle space with no larger trace. The iteration artifact
proves the exact telescoping cost identity. It also gives a genuine
relative starting certificate on F_2 x Z for which every finite
independent-priority stage leaves trace at least delta_G-2p>0.
Contractivity and eventual acyclicity of the limiting edge set
therefore do not supply the universal decay estimate.

Allow added edges to escape a fixed decreasing sequence. Section 5
of the iteration artifact proves that adding edges of cost a, while
preserving the full generated relation, adds exactly a to the cycle
certificate. This extends the cost identity to nonmonotone exchanges.
It still needs a rule capturing more trace than additions introduce.
Section 6 checks why sparsely reconnecting a limiting forest cannot
be treated as this same-relation step, and Section 7 rules out an
unpaid finite edge-count improvement on a forest. Neither audit
rules out globally coordinated measurable exchanges.

Retain the full saving in the stopping test. Sections 8--10 of the
iteration artifact prove that these updates cannot increase the
low-spectrum dimension of the certificate. A universal trace-zero
conclusion for all genuine near-optimal initializations would force
the stronger cost--Betti equality, as shown by explicit zero-kernel
certificates on invariant-copy extensions whose action cost is
already equal to the base cost. The actual sufficient target is
Tr(K_n)-sum_{i<n} eta_i<=delta, allowing positive trace to remain.
This avoids imposing annihilation of all residual spectrum, but
the signed change is exactly added edge cost minus deleted edge
cost. A general geometric choice achieving it is still missing.

Check whether the allowed moves exclude the optimum. Section 11 of
the iteration artifact proves that one charged addition and bounded
connected deletion can approximate any supplied base competitor.
The supremal net saving is exactly c(H)-C(X); bounded replacements
therefore do not themselves exclude optimal costs. The missing step
is to obtain the competitor on the base from source information.
Section 12 verifies a successful choice on the sprinkled-forest
T_4 x Z benchmark: coherent marked crossings give an explicit
geometric tail, a bounded retraction at each stage, and cost and
trace tending to one and zero respectively. This escapes the
priority obstruction using the product geometry already available
in that known family. It does not descend an arbitrary source.

Control cycle dimension in Bernoulli cost minimizers. The conditional route
`fpbs-bernoulli-lower-bound-from-cycle-tails` proves the comparison from the
open `fpbs-bernoulli-cycle-tail-compactness` and the established cost--Betti
lower bound. It would show C(b)=1+beta_1, a stronger assertion than Fixed
Price alone. The explicit F_r x Z reduced-circulation calculation in
`research/artifacts/fpbs/docs/cost-cycle-structure.md`, Section 8, verifies
a sufficient tail bound in that family, not for arbitrary Gamma.

Descend through the product. By the variational identities, C(b) = C(a x b) would follow from finite routing plans on a x b whose budgets approach C(a x b) and whose conditional traffic defect for the projection onto b tends to zero. The two probability-space coordinates are independent, but the orbit observations inside the a-coordinate are not, so the finite conditional-noise simulation that settles the other projection does not apply in reverse. The localization theorem reduces what must be transported to finitely many binary reuse flags, and the argument then stops at exactly that point (reuse-localization artifact, Sections 4 and 7; response 55, Sections 4 and 6).

Optimise a canonical graphing instead. Replacing the comparison by an action-independent cycle optimiser fails: the universal priority-deletion scheme converges to the free minimal spanning forest, whose density stays above the cost of a fixed-price-one group (response 47, Section 3, recorded in `fpbs-priority-deletion-density-above-action-cost`).
