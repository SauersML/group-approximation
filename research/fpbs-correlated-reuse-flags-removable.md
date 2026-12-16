---
rg: 2
id: fpbs-correlated-reuse-flags-removable
kind: claim
title: Group-correlated reuse flags can be removed without increasing completed cost
refuted_by:
  - fpbs-rank-100-amalgam-has-no-fixed-price
artifacts:
  - research/artifacts/fpbs/docs/sparse-base-surgery.md
  - research/artifacts/fpbs/docs/cost-rank-duality.md
  - research/artifacts/fpbs/docs/finite-fiber-cost-descent.md
  - research/artifacts/fpbs/docs/binary-descent-entropy-tail.md
  - research/artifacts/fpbs/docs/relative-cycle-exchange.md
  - research/artifacts/fpbs/docs/fixed-price-reuse-localization.md
  - research/artifacts/fpbs/docs/fixed-price-reuse-compression.md
  - research/artifacts/fpbs/responses/55_0909-215618.md
  - research/artifacts/fpbs-furstenberg-zimmer-cost-tower-2026-09-17.md
  - research/artifacts/fpbs-perturbative-reuse-removal-fails-2026-09-17.md
  - research/artifacts/fpbs-graph-perturbative-removal-fails-all-groups-2026-09-17.md
---

**REFUTED (2026-12-15)** by `fpbs-rank-100-amalgam-has-no-fixed-price`. By `fpbs-traffic-variational-cost-identities` this claim would make the
projection `a x b -> b` preserve cost, and `C(a x b) = C(a)` by `fpbs-bernoulli-noise-does-not-change-cost`. For that group some
free `a` has `C(a) < C(b)`. The text below was written while this was open.

**Statement (false).** For a factor map pi from a free action Y onto a free action X of a finitely generated group, and in particular for the projection a x b -> b onto a Bernoulli action, prove that there are finite routing plans on Y with budget tending to C(Y) whose conditional traffic defect for pi tends to zero. Equivalently, prove that every free extension generated over its base by the orbit name of one binary observable preserves cost; equivalently, that the pushforwards of the unused-edge measures and of the repeated-use measures can be made asymptotically singular while the near-optimal edge budget is preserved.

This is the isolated remaining step of the reuse programme. The savings to be preserved are those of a connection used many times and paid for once, and the question is whether they can depend irreducibly on group-correlated information of the source action. No route establishes it.

**Scope audit, September 12, 2026: this claim restates cost preservation rather than reducing it.** For one fixed free factor pi, the requested plans exist exactly when C(X)=C(Y). If they exist, the zero-gap criterion of `fpbs-traffic-variational-cost-identities` gives equality. Conversely, if C(X)=C(Y), lifts of near-optimal base plans have J_pi=0 and budget tending to C(Y). Over all free factor maps of one finitely generated group, the claim is therefore fixed price for that group by `fpbs-factor-invariance-equals-fixed-price`; this is the third form already recorded in `fpbs-cost-drop-witnessed-by-one-binary-observable`. On the product projection a x b -> b it is C(a x b)=C(b). With `fpbs-bernoulli-noise-does-not-change-cost` that is C(a)=C(b), which with `fpbs-bernoulli-maximal-cost` is equivalent to the target of `fpbs-bernoulli-lower-bound-from-reuse-removal`. A counterexample for a single pi would be a group without fixed price. The last attempt below records what a removal statement that genuinely reduces the problem must look like.

## Attempts

Apply sparse-region derandomization directly to a cheap source
graphing. Section 7 of the sparse-base-surgery artifact shows why
its boundary cannot be substituted for the ambient boundary required
by Fraczyk's Theorem 3.10. On F_2 x Z, fixed-label generating graphings
of cost tending to one admit finite-component cuts of vanishing cost,
but every finite-component cut of the full product Cayley graphing
costs at least one. The theorem can still cut sparse BASE regions;
it does not choose a cost-preserving base graphing from a source one.

Dualize optimized subgraph cost as a matroid rank. The proved
`fpbs-cost-subgraph-rank-obstruction` rules out a monotone or
submodular rank that both attains cost and is consistent under
edge restriction. Two commuting extensions of the F_r treeing
give costs 1,1,r,1 for A,B,their intersection,their union.
Even zero relative completion cost leaves the retained treeing's
edge cost r. An ambient-dependent dual certificate remains possible,
but the graphing-matroid theorem for planar duals does not supply
one for an arbitrary Cayley graph. The precise literature scope
and the failed extra axiom are recorded in the cost-rank artifact.

Repair connections shared by whole components. The proved
`fpbs-infinite-contact-zero-relative-cost` constructs arbitrarily
cheap repairs on the original action when the graph of infinite
contacts between retained components is connected. This can replace
the traffic construction's direct demand repairs. The shared-repair
artifact also proves that determinantal cycle deletion leaves no
finite cut in its component quotient. A recursive parallel-path
counterexample rules out inferring sparse-sprinkling connectivity
from that weaker cut property alone. Suitable contacts at the
source budget, or a stronger repair mechanism exploiting the
actual determinantal law, remain to be constructed.

There is now a sharper limitation of this repair criterion in
Sections 6--7 of the same artifact. The uniform forest on F_2 x Z
has zero optimized relative repair cost in its free forest-times-
Bernoulli action, but sparse independent sprinkling fails by BLPS
Theorem 13.7. Rare whole columns and layers give an explicit
dependent repair on an enlarged space. Their law cannot be copied
into Bernoulli because of a nontrivial Z-invariant marking event.
Thus neither infinite contacts nor reproduction of that successful
helper law can be required as a universal route to cost preservation.

Start with finite fibers, then pass to a limit. The proved
`fpbs-finite-fiber-cost-bound` gives C(X)-1<=q(C(Y)-1) for a uniform
q-point factor. This excludes finite-to-infinite cost loss in that
setting and proves equality at cost one. Exact equality at arbitrary
cost is equivalent, over all groups, to finite-index multiplicativity
for specified free actions; the finite-fiber artifact proves both
directions without assuming either universal assertion. Complete-section
induction alone does not supply that equality. Section 10 of the
conditional-traffic artifact does prove C(Z_r) decreasing to C(Y)
when increasing factor sigma-algebras exhaust Y over a finite-cost
base. A tower of cost-preserving finite-fiber factors would therefore
suffice where it exists. Neither cost preservation at the finite stages
nor such a tower for arbitrary binary symbolic extensions is proved.

Choose an approximately equivariant label in each finite fiber.
Sections 5--6 of the finite-fiber artifact prove C(X)<=B+W, where
W counts routing traffic across label switches. But the explicit
two-point chi-extension of Bernoulli F_2 x C_2 satisfies
r+W>=2-sqrt(3) for every labeling and every finite plan for the
five symmetric generator demands, while both costs are 3/2.
Therefore requiring vanishing W together with vanishing uncovered
requests is too strong. W can overcount actual missing connections;
this rules out that criterion, not all selection-based repairs or
vanishing of the conditional defect J required by the open claim.

Replace source information by a relative cycle operator. Conditional
averaging preserves the surplus trace exactly, but the determinantal
law of that operator can lose connectivity even for a finite extension
with a connected source treeing. The relative-exchange artifact proves
this and gives a working finite-block replacement in the same known
family. Its generalization would need a bound on the actual repair
graphing, not just a dimension count.

Reveal the flags. The localization theorem produces an intermediate factor on which the defect is exactly zero, but it resolves the penalty by retaining information; the flags remain measurable in an extension of the base, and fixed price needs an argument that forgets them (reuse-compression artifact, Section 7).

Copy the source process outright. Reproducing the finite statistics of an arbitrary free action inside a Bernoulli action is impossible (`fpbs-source-statistics-not-reproducible-in-bernoulli`), so a transport theorem may preserve only the achievable cost. The reuse programme is the attempt to say which part of the process actually has to be preserved.

Simulate the flags by independent colouring. The finite conditional-noise simulation removes independent Bernoulli information for every finitely generated group, but it needs the added coordinates to be conditionally independent once the base point is fixed. The observations f(yg) inside the forgotten a-coordinate are generally not independent, and sampling group-coherent source states independently at different vertices need not define the original extension or preserve its routing certificates; averaging over a whole hidden action can destroy connectivity and the repeated-use discount (reuse-localization artifact, Sections 5 and 7; response 53).

Push the information limit for a fixed plan. Conditional Jensen gives only nonnegativity of the defect, and the L1 contraction gives monotonicity along an increasing information chain; neither supplies an upper bound tending to zero, and the optimisation is over plans that change as they approach optimal cost (reuse-compression artifact, Sections 2 and 3).

Make the signal negligible. Relative to a cost-one hyperfinite spine the flags can be supported on a set of arbitrarily small measure, but a rare connector may serve many requests: a hypothetical gap Delta with relative budget b forces traffic at least Delta/b, and no uniform traffic bound is available (reuse-localization artifact, Section 6).

Control one-site flag entropy. The proved
`fpbs-binary-entropy-traffic-tail-bound` supplies the positive estimate
J<=T H/(2 log 2)+sum_j integral Q_j 1_{Q_j>T}, with Q_j=(k_j-1)_+
and H the sum of the integrated conditional entropies of every reuse flag.
Vanishing H and uniformly integrable repeated traffic therefore suffice
along source-near-optimal plans. The tail control is not proved universally.
On one fixed Bernoulli Z times 2-adic odometer factor, the same artifact
constructs fully covered plans with two fixed labels, exact optimal budget
B=1, H->0, and J=1. Both actions have cost one and admit other plans with
J=0. Thus this countermodel rules out the entropy-only inference for
specified plans, not cost preservation or any named live route.

Unite independent copies of a source graphing. This preserves generation but
can destroy optimality even when every input attains the action cost. The
September 10 calculation in the reuse-compression artifact, Section 8,
uses M Nielsen bases of F_2 over a finite trivial extension: each input
costs 2, whereas the union of k independent copies costs exactly
1+M(1-(1-1/M)^k), tending to M+1. The infinite union is base measurable,
but its excess cost is arbitrarily large. A successful version must also
remove edges with a proved cost and connectivity bound. The example does
not exclude such removal and is not a counterexample to this open claim.

Test the claim where fixed price is known, then ask what removal can add.
Where the graph has a fixed-price theorem, every factor map preserves cost,
so the claim holds, witnessed by lifted base plans rather than by removing
flags from a source plan. This covers amenable groups, inside
`fpbs-amen2-fixed-price-one`; closed orientable surface groups, in
`fpbs-fibered-3-manifold-cost-inputs`; and SL_3(Z), the case R=Z, r=3 with
trivial H of `fpbs-elementary-matrix-semidirect-fixed-price-one`. No such
test can separate the claim from fixed price. For the same reason neither
consuming route is invalid: each is a correct deduction from a premise
equivalent to its target, not a reduction to something weaker.

The equivalence survives every added plan property of the same form. Let P
be a property of plan sequences that, together with B->C(Y), forces
J_pi->0, and that lifts of near-optimal base plans satisfy. Then "some
source-near-optimal plans satisfy P" is again equivalent to C(X)=C(Y). The
moving-cutoff form of `fpbs-binary-entropy-traffic-tail-bound` is an
example: lifted plans have H=0 and bounded traffic. Its fixed-cutoff
uniform-integrability form implies cost preservation but is not known to
follow from it, so it is a priori stronger, not weaker. A removal statement
that is not a restatement must therefore do one of two things. It can
quantify over the given plans, deriving the new plans from arbitrary
source-near-optimal ones through edits of explicitly bounded cost and
defect. Or it can be restricted to a family of factor maps or groups where
an independent argument applies, which would give a new fixed-price class.
Either hypothesis can fail without refuting fixed price. No statement of
either kind is proved here.

Split the extension along its Furstenberg-Zimmer tower (September 17, 2026,
artifact `fpbs-furstenberg-zimmer-cost-tower-2026-09-17.md`). This is a
restriction of the second kind, taken twice. Jamneshan's relative dichotomy
needs no ergodicity and works for any group; it is imported as
`relative-furstenberg-zimmer-dichotomy`. Start at B_X and climb a countable
transfinite tower of intermediate free factors. Successor steps are
relatively compact, limits are generated sigma-algebras, and Y is relatively
weakly mixing over the top stage. Continuity along increasing factors, (10.1)
of `fpbs-traffic-variational-cost-identities`, passes the limit stages. So
`fpbs-compact-weakly-mixing-tower-decomposes-cost-preservation` is
established: cost preservation along relatively compact extensions (P_c)
together with cost preservation along relatively weakly mixing extensions
(P_w) gives this claim, for every group separately. The route
`fpbs-reuse-removal-from-compact-and-weakly-mixing-steps` records this with
the two open halves `fpbs-compact-extensions-preserve-cost` and
`fpbs-relatively-weakly-mixing-extensions-preserve-cost`.

Census of the explicit removal countermodels. The finite-fiber switching
obstruction on F_2 x C_2, the 2-adic odometer tail, determinantal deletion on
T_{2r} x C_M, and independent unions on X x {0..M-1} are all relatively
compact extensions. The column/layer marking law of shared-component-repair
Section 7 is relatively weakly mixing, but it is a realization obstruction on
a group of known fixed price, not a budget countermodel. So nothing recorded
refutes a removal method on P_w. What remains open is still hard. P_w with
`fpbs-bernoulli-noise-does-not-change-cost` gives C(a) = C(b) for every free
weakly mixing a, via a x b -> b (artifact Section 4). P_c contains the
finite-fiber and finite-index questions. Neither half is proved, and each can
fail without the other failing. This attempt does not close the claim.

Remove the flags from a given plan by edits of vanishing measure (September
17, 2026; perturbative-removal artifact). This class is dead. The proved
`fpbs-perturbative-reuse-removal-fails` uses the factor Bernoulli Z x Z/2 onto
Bernoulli Z, where both costs are one. Its plan D has label +2 on parity 0 and
+3 on parity 1, with B = 1 and J = 1. Every plan with B <= 1+beta and
J <= delta differs from D in used-edge measure by at least
(1-2beta-81delta)/65. So no statement "for every source-near-optimal plan
sequence there are plans at vanishing edit distance with J -> 0" holds, for
any family containing this factor. Flag deletion, sparse sprinkling, rare
repairs and local recoding of a given plan all fall in this class. The
invariant is base-conditional label occupancy, which edits move only in L1.
The step where each member dies is
`fpbs-small-defect-reuse-on-high-occupancy-edges`: small J confines reuse
to copies of occupancy near one or to rare base regions. D has none, and on Z
each request needs two single-use steps, which exceeds the single-use budget.
Per-plan removal survives only with macroscopic rebuilds, at distance at least
a fixed fraction of the budget; the direct plan lies at distance 2.
This is not a counterexample to the claim. Whether perturbative removal fails
for every infinite finitely generated group is open.

**Vanishing graph edits, every infinite finitely generated group (September 17, 2026, swarm-0917 w5).**
Status: dead approach. The obstruction is established as
`fpbs-graph-perturbative-removal-fails-all-groups`
(`research/artifacts/fpbs-graph-perturbative-removal-fails-all-groups-2026-09-17.md`).
It answers the open question above. Let Y = Y_0 x [0,1]^Gamma, pi = pi_0 o pr,
and let S have |S| > C(Y), which a redundant generator always gives. Measure
edits in the graph metric d_G = sum_h integral |m_h - m'_h|, with m_h(z) the
used multiplicity of the edge {z, z h} in either orientation. This metric
ignores copy ownership, and d_G <= 2d. Relocate a near-optimal base graph
inside Borel Voronoi cells by uniformly random permutations drawn from the
noise. This gives plans D_n with B(D_n) -> C(Y) and every occupancy
E[m_h | pi] <= 1/2. Every plan with B' <= C(Y)+beta and J' <= delta has
d_G(D_n, D') >= (|S| - C(Y) - beta - (1+8|S|)delta)/(6|S|).
The invariant is base-conditional edge occupancy. Every member dies at one
step: by the high-occupancy lemma, all light traffic is at most B' - r' + J'.
Every request needs one light first step or starts on a heavy occurrence, so
B' >= |S| - J' - 2|S| eta'. Small defect near budget C therefore forces heavy
mass about (|S| - C)/(2|S|), and D_n offers none within small d_G.
Graph-perturbative removal is thus false in every group and in every factor
family closed under noise extension. Recoding flags or re-owning copies
cannot help, and any per-plan removal must move a constant fraction of the used
graph. Untouched: cost preservation itself, macroscopic rebuilds, source plans
chosen by the statement, factors not split by independent noise, and request
sets with |S| = C (only wave 4's Z example there).
