---
rg: 2
id: fpbs-fixed-price-universal
kind: claim
title: All free probability-preserving actions of each countably infinite group have equal cost
root: true
goal: true
artifacts:
  - research/artifacts/fpbs/docs/binary-descent-entropy-tail.md
  - research/artifacts/fpbs/navigation.md
  - research/artifacts/fpbs/docs/sparse-base-surgery.md
  - research/artifacts/fpbs/docs/isoperimetric-test-descent.md
  - research/artifacts/fpbs/docs/cost-rank-duality.md
  - research/artifacts/fpbs/docs/relative-cycle-exchange.md
  - research/artifacts/fpbs/docs/priority-assessment-2026-09-09.md
  - research/artifacts/fpbs/fixed-price-percolation.md
  - research/artifacts/fpbs/docs/fixed-price-reuse-localization.md
  - research/artifacts/fpbs/docs/fixed-price-conditional-traffic.md
---

**Claimed to be false (checked 2026-12-15).** OpenAI, *A group without fixed price*, 5 October 2026, an unrefereed preprint in
<https://github.com/openai/math>, Theorem 1.1, gives a finitely generated group (an amalgam of a free group of rank 100 with a direct
product) with two essentially free actions of different cost. The statement was read here; the proof was not checked,
and no citation route exists yet. The claim to cite it under is `fpbs-fixed-price-counterexample-exists`. The text below predates this.

**UNIVERSAL GOAL; OPEN in this graph.** For every countably infinite group `Gamma`, any two
essentially free probability-measure-preserving actions of `Gamma` on standard
probability spaces have the same cost.

**Entropy and traffic refinement (September 12, 2026).** The established
`fpbs-binary-entropy-traffic-tail-bound` bounds the conditional descent
defect by a truncated traffic multiple of the total one-site flag entropy
plus the repeated-traffic tail. Vanishing entropy and uniformly integrable
traffic along near-optimal plans would therefore give descent. Neither is
supplied universally. An explicit sequence of optimal plans on one fixed
odometer extension has budget one, entropy tending to zero, and defect
exactly one; it proves the need for additional traffic control in that
inference. Both actions in the example have cost one, so the example does
not refute cost preservation.

**Scope audit, September 10, 2026.** The current proof search targets this
universal statement. The earlier September 9 priority assessment is historical.
The live reuse route still needs both
`fpbs-correlated-reuse-flags-removable` and
`fpbs-fixed-price-countable-from-finitely-generated`. The MSI validation report
`research/artifacts/fpbs/exploration-information-validation.json` now records
the computed Fixed Price frontier and the reuse premise's dependency path,
in addition to checking that this goal remains open. These are graph checks,
not mathematical proof verification.

The traffic variational identities have now been extended to every
countable group when the base action has finite cost
(`fixed-price-conditional-traffic.md`, Section 9). The repair budget
includes the complete tail of a fixed finite-cost base graphing.
Thus finite generation is not essential for that characterization.
Producing vanishing defect remains open, as does exclusion of a
finite-cost free extension over an infinite-cost free base. The
extension does not establish the finitely-generated-to-countable
passage required by the current root route.

Uniform finite fibers now exclude one part of the mixed-cost issue:
`fpbs-finite-fiber-cost-bound` proves C(X)-1<=q(C(Y)-1) for a
uniform q-point free factor. It also identifies exact preservation
for all such factors with the finite-index multiplicativity question
for specified actions; that equality has not been proved here.
The increasing-factor limit step is valid over a finite-cost base,
but cannot supply cost preservation at its finite stages.

The same bound applied to the invariant set of largest conditional
atoms excludes finite-cost sources over ergodic infinite-cost bases
whenever the conditional measures have an atomic part. A mixed-cost
factor with an ergodic infinite-cost base would therefore need
nonatomic conditional measures. That remaining case is not excluded.

Rechecked [Abert--Weiss, Corollary 2](https://arxiv.org/pdf/1103.1063) and
[Tucker-Drob, Corollary 6.22](https://arxiv.org/pdf/1211.6395): the former
has the stated finite-generation hypothesis; the latter extends cost
monotonicity under weak containment in specified cases, including when the
weakly containing action has finite cost. Neither statement supplies the
reverse comparison between arbitrary free actions. The
[higher-rank theorem](https://annals.math.princeton.edu/articles/22425)
settles its stated class of lattices, not this universal claim.
The July 2026 [product-neighbourhood preprint, Introduction and Theorem 1.1](https://arxiv.org/html/2607.20273v1)
also explicitly lists the universal problem as open and gives a sufficient
finite-set criterion for fixed price one; that criterion is not asserted for
every group.

The reverse Bernoulli comparison now has a second conditional route,
`fpbs-bernoulli-lower-bound-from-cycle-tails`. Its additional open premise
is `fpbs-bernoulli-cycle-tail-compactness`. This would establish the stronger
Bernoulli cost--Betti equality and then use the homological lower bound for
all other free actions. The coherent sparse-column calculation in
`research/artifacts/fpbs/docs/cost-cycle-structure.md`, Section 8, verifies
the reduced-circulation estimate for F_r x Z only. The universal compactness
assertion and the countable-group passage remain open.

A third conditional route now uses
`fpbs-relative-cycle-block-localization`. The proved connected-rounding
bound is C(X)<=c(Phi)+(1+2d M^2)Tr(P_out K), where K is the relative
cycle operator and P_out records edges crossing finite connected
blocks. This controls the actual cost of a generating base graphing.
Finding near-optimal source graphings and blocks making that error
vanish remains OPEN. The new route compares relative surplus and
does not require cost--Betti equality. Its computed dependency path
is included in the MSI validation report.

The cost of an action is the infimum of the costs of the graphings that
generate its orbit equivalence relation, a graphing's cost being half the
expected degree of its graph; see Gaboriau, *What is... cost?*,
arXiv:1011.2294, for the definitions and for the value `1` as a lower bound
for every aperiodic relation. A group all of whose free actions share one cost
is said to have **fixed price**. *Fixed price one* is the strictly stronger
statement that the shared value is `1`. The two must never be interchanged;
the distinction is load-bearing in every item below.

**What is known unconditionally.**

* *Bernoulli maximality.* For finitely generated `Gamma`, Abert--Weiss,
  arXiv:1103.1063, Corollary 2, prove that Bernoulli actions are weakly
  contained in every free action and therefore have maximal cost,
  `C(alpha) <= C(b_Gamma)` for every free `alpha`. This is
  `fpbs-bernoulli-maximal-cost`, imported by the citation route
  `fpbs-bernoulli-maximal-cost-reference`. It supplies one of the two
  inequalities. Proving `C(alpha) >= C(b_Gamma)` for every free `alpha` is
  the entire remaining content of the goal in the finitely generated case.
* *Property (T) gives cost one, not fixed price one.* Hutchcroft--Pete,
  *Kazhdan groups have cost 1*, arXiv:1810.11015, prove that every countably
  infinite group with property (T) has cost `1`; their abstract adds "It
  remains open if they have fixed price 1". Recorded as
  `fpbs-kazhdan-groups-have-cost-one`. The distance between an infimum over
  actions and a common value is precisely what this goal must close.
* *Amenable groups.* Every amenable group has fixed price, with cost `1`
  (Lyons, arXiv:1109.5418, Section 1, attributing this to Gaboriau 2000).
* *Cost and the first L2-Betti number.* `beta_1^(2)(Gamma) <= C(alpha)-1`
  for every free action of an infinite group, recorded as
  `fpbs-amen2-betti-cost-input`. It bounds cost from below; it never supplies
  action-independence.
* *The one proved bridge to percolation.* Lyons, arXiv:1109.5418, Section 1:
  if `Gamma` does not have fixed price with cost one, then every one of its
  Cayley graphs has a parameter at which infinitely many infinite clusters
  appear almost surely. Recorded as
  `fpbs-non-fixed-price-one-has-nonuniqueness`; it is the only established
  implication in this graph running from cost to
  `fpbs-benjamini-schramm-universal`.

**Decomposition supplied by the 2026-09-08/09 archive.** One live route
targets this claim: `fpbs-fixed-price-from-bernoulli-cost-equality` sandwiches
every free action of a finitely generated group between the Abert--Weiss upper
bound `fpbs-bernoulli-maximal-cost` and the missing reverse inequality
`fpbs-free-action-cost-at-least-bernoulli-cost`, then transfers to countable
groups through `fpbs-fixed-price-countable-from-finitely-generated`. Only the
upper bound is in hand. Four further routes are recorded and dead, each killed
by an established obstruction: `fpbs-dead-copy-source-correlations`
(`fpbs-source-statistics-not-reproducible-in-bernoulli`),
`fpbs-dead-fusf-connected-betti-descent`
(`fpbs-fusf-not-connected-on-some-cayley-graphs`),
`fpbs-dead-limit-graphing-connectivity`
(`fpbs-cost-one-routes-cannot-be-uniformly-tight` and
`fpbs-reciprocal-shortest-route-obstruction`), and
`fpbs-fixed-price-via-priority-deletion-optimality`
(`fpbs-priority-deletion-density-above-action-cost`).

The rest of what the archive supplies is class-level theorems and constructive
targets, all of which leave the universal quantifier untouched:

* fixed price one for whole classes -- `fpbs-amen2-fixed-price-one` (all
  two-generated subgroups amenable), `fpbs-bounded-exponent-two-groups-fixed-price`
  (bounded-exponent 2-groups, via Held's infinite-abelian-subgroup theorem),
  `fpbs-sc-fixed-price-family` and `fpbs-tfl-fixed-price` (explicit
  small-cancellation and torsion-free families), `fpbs-priority-composite-fixed-price`
  (composite-order profiles with divergent detour sums);
* every-action upper bounds that do not reach one -- `fpbs-qb-action-bound`
  (`C <= U_n` for `B(2,n)`, with `U_n -> 2`), `fpbs-prime-divisor-upper-cost`,
  `fpbs-burnside-common-upper-cost` (a single supremal cost `c_n` shared by
  every infinite subgroup of the large odd Burnside family);
* counterexample reductions -- `fpbs-two-generator-action-cost-witness` and
  `fpbs-positive-cost-two-generated-nonamenable` localize any cost gap to a
  two-generated nonamenable subgroup; `fpbs-burnside-explicit-action-pair`
  exhibits two free ergodic actions of `B(2,n)` with costs `c_n` and
  `1+(c_n-1)/n`, which differ exactly when `c_n>1`;
* the reuse-information programme of responses 47--55, whose remaining step
  is stated below.

**Refutation doctrine.** A counterexample does not land as a route into this
goal. It lands as an ESTABLISHED negation claim,
`fpbs-fixed-price-counterexample-exists`, which is currently an OPEN claim
carrying its own `## Attempts`. Only when that claim is established does this
goal acquire `refuted_by: [fpbs-fixed-price-counterexample-exists]`. The two
concrete attacks on it are the Kazhdan positive-rank-gradient route
(`fpbs-kazhdan-rankgradient-counterexample-reduction`, itself established as a
conditional implication, feeding on the OPEN `fpbs-kazhdan-positive-rank-gradient`)
and the Burnside pair `fpbs-burnside-positive-upper-cost` together with
`fpbs-burnside-explicit-action-pair`.

**Decision note, 2026-09-09.** The user forwarded the closing priority verdict
of the session that produced this archive
(`research/artifacts/fpbs/docs/priority-assessment-2026-09-09.md`).
Benjamini--Schramm is the PRIMARY affirmative target; Fixed Price is the
class-level one, better aligned with the archive's constructions for producing
further special cases but not thereby closer to its universal solution. Two
consequences were recorded. First, by Lyons the only remaining case of the
cost route to percolation is the nonamenable fixed-price-**one** class, so a
Benjamini--Schramm counterexample would have to *satisfy* Fixed Price for its
group. Second, proving fixed price one for one more nonamenable group does not
advance Benjamini--Schramm at all: it moves the group into the class where the
cost obstruction supplies no threshold separation. Work on this goal should
therefore be spent on comparisons between different actions of one group, not
on new cost-one families.

**Cross-links outside the fpbs region.** The cost/L2-Betti inequality
`fpbs-amen2-betti-cost-input` is the same Gaboriau input used by the
repository's treeability obstructions: `sl2-homogeneous-action-is-not-treeable`
excludes treeings of an S-arithmetic orbit relation from `beta_2^(2)>0`, and
`non-ce-relation-is-not-treeable` excludes them from failure of Connes
embeddability. Those are obstructions to treeability of a fixed relation, not
statements about equality of costs across actions, so they bound this goal's
vocabulary rather than its content.

## Attempts

* **Use sparse FIID geometry and measurable separator descent.**
  `fpbs-sparse-base-connected-cycle-rounding` combines Fraczyk's sparse
  FIID theorem for exact groups with Lovasz's separator transfer theorem.
  It supplies small cuts on the original Bernoulli base and connected
  rounding of relative cycle certificates supported in a sparse base
  region. The proof pays cut rank without a block-size multiplier.
  Arbitrary source-near-optimal certificates are not known to have that
  support, and nonexact groups remain outside the imported hypothesis.
  The new `fpbs-measurable-matroid-approximate-exchange` supplies essential
  forests; it does not supply the missing orbit-connectivity assertion.
  See the linked artifact for the exact interfaces and restrictions.

* **Descend along a factor map (the archive's main line, responses 48--55,
  `docs/fixed-price-reuse-localization.md` and `docs/fixed-price-conditional-traffic.md`).**
  For an equivariant factor `pi: Y -> X` of free actions, lifting a base
  graphing gives `C_Y <= C_X` immediately; the goal needs descent. The
  reuse-localization theorem (Section 1 of the first note) proves that for
  every `epsilon>0` the extra information can be compressed to an intermediate
  factor generated by finitely many *binary* reuse decisions -- whether a
  given added edge is used more than once -- at a cost penalty below `epsilon`,
  and Corollary D makes the reuse signal rare when `C_Y=1`. **Where it dies:**
  Section 7 of that note states the missing statement exactly. One must choose
  source-near-optimal routing plans with vanishing *conditional* traffic
  penalty for the projection `a x b -> b`, equivalently prove cost preservation
  for all free binary symbolic extensions. Nonnegativity of the Jensen gaps, a
  finite alphabet, martingale convergence for a fixed plan, and smallness of
  the reuse signal's measure each fail to give that simultaneous optimization.
  The note's own warning (14) shows only that a hypothetical gap forces
  unbounded traffic multiplicities, not that the gap is absent.
* **Remove the correlated information by replacing it with independent
  randomness.** Bernoulli information can be discarded without changing cost
  (Theorem C of the same note gives `C(a x b) = C(a) <= C(b)`). **Where it
  dies:** applying that theorem to the other projection `a x b -> b` would
  confuse independence of the two probability-space coordinates with
  independence of the orbit labels in `a`, which is unavailable for arbitrary
  `a`. An edge may serve many requests while being paid for once, and a
  low-cost graphing can use long-range correlations to decide which edges are
  shared; the priority assessment, Section 4, states this as the structural
  reason the reverse Abert--Weiss inequality resists estimate-shrinking.
* **Identify action cost with a canonical spanning-forest algorithm.**
  Response 47 tested the natural universal extension of the finite-priority
  deletion construction: give every edge an independent priority, inspect all
  sufficiently short cycles, and delete an edge whose cycle-mates all have
  lower priority. It is defined on every Cayley graph and keeps the finite
  induction that guarantees connectivity. **Dead as an optimality claim:**
  response 47 exhibits a group already known to have fixed price one on which
  this algorithm's edge density does not approach the minimum graphing cost.
  No canonical local deletion rule can therefore compute action cost.
* **Prove fixed price one for one more class and iterate.** The archive's
  class results above are genuine, and the explicit Burnside bound of
  response 34 (`docs/fixed-price-burnside-explicit-bound.md`) is quantitative.
  **Where it dies:** Section 6 of that note proves `n(2-U_n)/log n -> 1`, so
  the explicit bound tends to two, not one, and Section 7 shows the
  construction does not self-improve: reapplying it to the thinned graphing
  returns the same bound rather than multiplying the excess by a factor below
  one. Section 5 of the priority assessment adds the strategic version -- the
  universal obstacle is a comparison, so another cost-one family does not
  approach it.
* **Refuting the conjecture** is represented by
  `fpbs-fixed-price-counterexample-exists`, not by a route into this goal.
* **Recast cost as a monotone invariant that every free action computes
  (reframing lane, 2026-09-17).** Rank gradients of canonical towers do not do
  this.
  - Le Maitre's `t([R]) = floor(C(R)) + 1` makes `C - 1` a compression-tower
    rank gradient.
  - The profinite induction formula gives `C(a x P) - 1` as a Farber-chain
    gradient of restrictions.
  - Each of these is a cost-preserving recoding, so action-independence stays
    exactly the flagship. The fractional (LP) version of cost is identically
    `1`. The linear version `1 + beta_1^(2)` is action-independent, but the
    transfer from it back to cost is the cost-versus-`beta_1` problem.

  The monotone object that works is the weak-star closed class `W_b` of
  processes weakly contained in Bernoulli. Cost moves the right way along it:
  `beta ≺ b` implies `C(b) <= C(beta)`. Running the Hutchcroft--Pete
  condensation inside `W_b` gives a dichotomy
  (`fpbs-hp-condensation-bernoulli-exit`) for every nonamenable group:
  - either exact cluster thinning leaves `W_b` exactly at the frequency stage,
    and then `C(b) <= 1 + |S|p/2`;
  - or it leaves at an ergodic stage with zero frequency and a non-hyperfinite
    cluster relation.

  Hyperfinite stages never exit, and nothing exits after the frequency stage.
  For Kazhdan groups, fixed price one follows from the first alternative along
  `p -> 0`; the converse is not proved. **Where it stops:** the scheme can be
  stranded at a zero-frequency non-hyperfinite stage, and it must be for free
  groups when `p < 1 - 1/r`. The open step is to control, for Kazhdan groups,
  condensation with coins constant on hyperfinite subrelations. By part (C)
  that modified scheme never leaves `W_b`.

* **Relocate the finitely generated case to one point of shift space
  (heretic lane, symbolic dynamics, 2026-09-17).**
  - `fpbs-finite-alphabet-models-suffice-for-fixed-price` shows that testing
    free ergodic finite-alphabet shift measures is enough.
  - `fpbs-fixed-price-iff-cost-lsc-at-bernoulli` uses Seward's approximate
    Bernoulli models to show that fixed price for a finitely generated group
    is equivalent to lower semicontinuity of cost at `lambda^G` along free
    ergodic shift measures. Counterexamples then take a race normal form
    against `fpbs-clopen-certificate-cost-transfer`.
  - `fpbs-window-local-cost-lower-bounds-fail-at-bernoulli` kills every
    window-local lower bound: measures that are iid and free on arbitrarily
    large balls, ergodic, aperiodic, with cost 1, converge to `lambda^G`. For
    `F_r` the jump is at least `r-1`.
  - The open statement is `fpbs-cost-lsc-at-bernoulli-shift-measures`, which
    is a restatement and not a weakening. Its route is
    `fpbs-bernoulli-lower-bound-from-cost-lsc`.
  - The finite-alphabet reduction, the semicontinuity equivalence, the
    certificate transfer and the window-local kill are OPEN, with their proofs
    kept as attempt artifacts: the referee vote of lens 1 was lost, while lenses 2 and 3
    returned *survives* (2026-09-17).

  **Where it stops:** freeness of the approximating models has to enter
  globally, and no invariant known here detects it at `lambda^G`.

* **Heretic audit: deny "cheap graphings are local structures on the Cayley host", and run the only nonlocal
  criterion (Bevilacqua--Bowen, arXiv:2510.05459, Theorem 8.1) on hyperbolic groups.**
  - **Shared unstated assumptions.** The hot families (finite models, entropy, host geometry, cohomology, quantifier
    shift) share three assumptions that nobody states:
    - (U1) cheap graphings come from bounded-range local structures on the Cayley host;
    - (U2) comparison happens inside the pmp actions of one group, through the independent joining with Bernoulli;
    - (U3) lower bounds are linear (`beta_1`-type) and constructive.
  - **Denying U1 and U2.** Denying U1 and U2 leads to infinite-measure actions and their Poisson suspensions. There,
    Bevilacqua--Bowen prove max-cost at most 1 from any amenable, partially doubly recurrent imp action with
    non-atomic infinite components (the group must be exact).
  - **What was proved.** `fpbs-hyperbolic-bb-criterion-obstruction` (ESTABLISHED, written proof) shows that for
    every nonelementary hyperbolic group such an action has three properties:
    - it has no boundary-pair map;
    - its Zimmer boundary map is a Dirac mass at a point `xi(x)`;
    - its return sets go infinitely deep toward `xi(x)` and have infinitely many other radial directions.
  - **What this kills.** Geodesic currents, horospheres, horofunction spaces, all their finite-measure extensions,
    every action with a coarse equivariant height, and Maharam extensions of measure classes with coarsely
    monotone Radon--Nikodym cocycles (Patterson--Sullivan type) are killed uniformly. **Failing step:** an equivariant finite
    "midpoint" set in `G` makes the crossing part of the diagonal action dissipative.
  - **Where it stops.** It is open whether a "deep spreading" amenable action exists for any Kazhdan hyperbolic
    group. If none exists, the Bevilacqua--Bowen route is dead for all hyperbolic groups, which is the class where
    fixed price is most in doubt.
  - **Denying U3.** This gives nothing new: the only nonlinear lower bound available is still Gaboriau's
    `beta_1^(2)`, and it is already action-independent.

* **Transplant the quasiconvex-null odometer class to a cocompact `Sp(n,1)` lattice
  (w12-026, `fpbs-quasiconvex-null-lattice-odometer-class-dies`,
  `fpbs-transverse-skeleton-ray-codes-are-match-rigid`).** Encode the `F_2`
  odometer letters as the basis of a malnormal quasiconvex free `F = <y, yxxyx>`
  inside a Kapovich subgroup. Insert `F`-transverse killing elements from a
  semigroup `W`, which by a semigroup Neumann lemma escapes every finite union of
  double neighbourhoods of infinite-index quasiconvex subgroups. The class is
  ergodic, nonatomic and quasiconvex-null on every torsion-free hyperbolic group.
  **Where it dies:** exact coset alignment (malnormality plus the tree of `F`)
  makes every transverse skeleton code match-rigid. By
  `fpbs-match-rigid-ray-codes-die-on-hyperbolic-groups`, the diagonal is then
  totally dissipative. A surviving ray-code certificate needs off-orbit matches.
  For skeleton codes these force insertions that fellow-travel cosets of `F` on
  unbounded lengths.

* **Off-orbit matches through non-transverse insertions on a cocompact `Sp(n,1)`
  lattice (w13-026, `fpbs-finite-to-one-quasigeodesic-ray-codes-die`).** The aim
  was to escape match rigidity by allowing insertions that fellow-travel cosets
  of `F`, so that off-orbit matches exist on a set of positive measure.
  **Where it dies:** off-orbit matches are not the invariant that decides the
  diagonal. On any hyperbolic group, a uniformly quasi-geodesic ray code whose
  position-to-endpoint map is finite-to-one forward and countable-to-one backward
  carries no class with a conservative diagonal. The proof uses a pigeonhole on a
  finite ball, then the finite fibre freezes the position, so joint returns run
  down one backward code line. This holds whatever its off-orbit matches. Recoding
  the lattice odometer (merging each insertion with its preceding `F`-run) makes
  off-orbit matches appear on half the space and fail (I1), yet the class still
  dies. For invariant measures, a survivor needs positive entropy or **infinite
  spelling multiplicity**: infinitely many forward words from `1` with a common
  endpoint, on a set of positive measure.

* **Infinite spelling multiplicity on a cocompact `Sp(n,1)` lattice (w14-026,
  `fpbs-backward-locally-finite-ray-codes-die`).** The aim was to escape the
  finite-fibre theorem by codes with infinitely many forward words sharing an
  endpoint. **Such codes exist and die:** a Toeplitz respelling of the lattice
  odometer code has continuum spelling multiplicity on full measure, zero
  entropy and the same class. **Where it dies:** the freezing step needs only
  that the code relation `R` (backward, forward endpoint pairs of code lines)
  has backward sections accumulating only at their forward point, and null
  forward sections. Respelling never moves `R`, and no entropy is used, so the
  positive-entropy route dies under the same hypothesis. Zero-entropy code
  classes have local dimension zero, so size filters are blind there. A
  survivor, of any entropy, needs **accumulating backward sections** of `R`.

* **Accumulating backward sections on a cocompact `Sp(n,1)` lattice (w15-026,
  `fpbs-ray-code-deaths-depend-only-on-the-current`).** The aim was to close the
  ray-code route by showing that quasiconvex-nullness forces the invariant
  current `mu_R` onto a backward-locally-finite set. **The closure is false:**
  the Markov code of the geodesic flow of a compact quaternionic hyperbolic
  manifold is uniformly quasi-geodesic, has a quasiconvex-null (Lebesgue) class,
  and a current equivalent to the Liouville current with nonatomic backward
  conditionals; it dies only by the Dini filter. **What was proved instead:** for
  codes with a finite invariant measure the death is decided exactly by the
  current (atomic, locally finite backward conditionals), not by the relation;
  at zero entropy the forward word determines the past. A survivor needs an
  essentially accumulating current over a Dini-singular class.

* **Toeplitz asymptotic pairs as the source of accumulation (w16-026,
  `fpbs-zero-entropy-accumulation-needs-tail-collapse`).** The aim was to get an
  essentially accumulating zero-entropy current from right-asymptotic pairs: one
  right ray with infinitely many left extensions. **Dead at the first step:** at
  zero entropy the past word is a.e. a function of the forward S-word, so all
  left extensions but one are rho-null. More generally, tail-equivalent futures
  with a common endpoint carry at most |Stab(eta)| pasts. So codes with finitely
  many tail classes per endpoint satisfy (LF_mu) and die. What is left is **tail
  collapse with separated pasts**: infinitely many tail-inequivalent typical
  futures that fellow-travel to one endpoint and whose pasts differ. Respelling
  collapses tails without separating the pasts, so the mechanism must use
  relators of Gamma.

* **Odometer cell-flip codes and tail collapse with separated pasts (w17-026,
  `fpbs-finite-measure-ray-codes-die-on-rank-one-lattices`).** The aim was a
  zero-entropy code on a surface group, then on an `Sp(n,1)` lattice, where an
  odometer picks the side of each relator cell and also drives the past.
  **Dead: the mechanism cannot exist.** Read the current as a finite measure of
  the geodesic flow on the compact quotient. At zero flow entropy the backward
  endpoint is measurable for the forward partition, via a thin-boundary
  partition and Poincare recurrence. So a.e. forward endpoint has **one** past
  endpoint, whatever the flip pattern. At positive flow entropy, Ledrappier--Young
  makes the forward class positive-dimensional, and the Dini filter kills it.
  So every ray code with a finite invariant measure dies on every cocompact
  rank-one lattice. A BB class `C` must have `C x C` carrying no equivalent
  invariant Radon measure. Open: **Radon-free crossing classes** (codes with no
  finite invariant measure).

* **Radon-free crossing classes, finite-fibre half (w18-026,
  `fpbs-finite-fibre-bb-classes-are-boundary-squares`).** The question was
  whether a conservative crossing diagonal over a boundary class `C` forces a
  sigma-finite invariant measure in `C x C`, and whether it must be Radon.
  **Settled for finite fibres; reduced exactly.** Fibre masses of an ergodic imp
  action over `dGamma` are a.e. finite or a.e. infinite. When they are finite,
  `h lambda_0` is a `Gamma`-invariant boundary measure `lambda`, infinite on
  every open set by minimality. So `lambda x lambda` is the forced measure in
  `C x C`, and it is nowhere Radon, which is why the flow-entropy kill cannot
  reach it. A fibre-mass Halmos count shows the crossing diagonal is
  conservative iff `lambda x lambda` is. Conversely, a conservative square makes
  `(dGamma, lambda)` itself an amenable PDR certificate, so it gives fixed
  price one. Such `lambda` exist on every hyperbolic group (Glimm--Effros).
  For cost `> 1` groups none has a conservative square. Open: the square problem
  (II_inf-square) on `Sp(n,1)` lattices, and infinite fibres (Maharam type).

- **w19-026 (2026-09-19), (II_inf-square): invariance put into the Dini count; the square problem stays OPEN.**
  Node `fpbs-invariant-boundary-squares-need-heavy-returns` (ESTABLISHED obstruction, full proof). For invariant
  sigma-finite `lambda` on `dGamma`, a two-sided North--South split bounds the return mass of `A1 x A2` at `g` by
  `a_g b_g`, where `a_g` is the expanded and `b_g` the contracted self-return. Invariance gives each of them a sphere-sum
  budget of `M lambda(A_i)`, and this bound fails for merely quasi-invariant classes. A conservative square therefore
  needs non-summable sphere maxima of the heavy self-returns. For nonatomic `lambda` these tend to 0, so the divergence
  must come from slowly vanishing masses. The atomic loxodromic pair `Gamma h^+ ∪ Gamma h^-` is sharp. The
  `Z`-calibration (Kakutani--Parry) shows that counting alone cannot decide the question. Next step: **(heavy-pair)**.
  Show that the attracting points `g_n^+` of coincident heavy elements must converge, which forces an atom (a kill).
  Otherwise build a nonatomic invariant `lambda` that imitates the loxodromic pair at vanishing scales.
