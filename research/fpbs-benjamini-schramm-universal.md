---
rg: 2
id: fpbs-benjamini-schramm-universal
kind: claim
title: Every nonamenable locally finite Cayley graph has a Bernoulli bond nonuniqueness interval
root: true
goal: true
artifacts:
  - research/artifacts/fpbs/docs/global-pivotal-tails-and-volume-defect.md
  - research/artifacts/fpbs/docs/direct-bs-new-results.md
  - research/artifacts/fpbs/navigation.md
  - research/artifacts/fpbs/docs/cluster-contact-mergers.md
  - research/artifacts/fpbs/docs/priority-assessment-2026-09-09.md
  - research/artifacts/fpbs/creative-branches.md
  - research/artifacts/fpbs/exploration.md
  - research/artifacts/fpbs/spectral-spike.md
  - research/artifacts/fpbs/exploration-pivotal-projections.md
---

**ESTABLISHED (2026-12-16)** by `fpbs-benjamini-schramm-via-openai`. This is a theorem of OpenAI, [*Nonuniqueness of percolation on nonamenable quasi-transitive graphs*](https://github.com/openai/math/tree/main/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026), 24 September 2026, Theorem 1.1, for bond percolation on all nonamenable quasi-transitive graphs. **What this changes for us:** the goal of the percolation programme is reached, by a proof from outside. All the classes of groups that we had kept as separate open cases are settled as well. What follows was written before we knew this.

For every nonamenable finitely generated group
`Gamma` and every finite symmetric generating set `S` not containing the
identity,

```text
p_c(Cay(Gamma,S)) < p_u(Cay(Gamma,S)),
```

where `p_c` is the threshold for the appearance of an infinite cluster and
`p_u` the threshold above which the infinite cluster is unique, for
independent Bernoulli **bond** percolation. Equivalently, by
Benjamini--Lyons--Peres--Schramm (1999), there is a single parameter at which
infinitely many infinite clusters appear almost surely. The
every-generating-set quantifier is essential: Pak and Smirnova-Nagnibeda
(2000) already produce *some* Cayley graph with a nonuniqueness phase for
every nonamenable group, and Section 6 of the priority assessment names the
passage from one convenient generating set to all of them as a real part of
the difficulty.

**What is known unconditionally.**

* *Hyperbolic and nonunimodular geometries.* Hutchcroft, *Percolation on
  hyperbolic graphs*, arXiv:1804.10191, proves `p_c<p_u` on every nonamenable
  Gromov-hyperbolic quasi-transitive graph; Hutchcroft,
  arXiv:1711.02590, proves `p_c<p_h<=p_u` whenever the automorphism group has
  a nonunimodular quasi-transitive subgroup, which covers `T_k x Z^d`.
  Recorded jointly as `fpbs-hyperbolic-and-nonunimodular-nonuniqueness`.
* *Acylindrically hyperbolic groups.* Choi--Seo, arXiv:2508.08932, prove a
  nonuniqueness phase on **every** Cayley graph of an acylindrically
  hyperbolic group, so relatively hyperbolic groups, mapping class groups and
  rank-one CAT(0) groups satisfy the full quantifier. Recorded as
  `fpbs-sc-choi-seo`.
* *The L2 criterion.* Hutchcroft, *The L2 boundedness condition in nonamenable
  percolation*, arXiv:1904.05804, states that boundedness of the critical
  connectivity matrix `T_{p_c}(u,v)=P_{p_c}(u <-> v)` as an operator on
  `l2(V)` implies this conjecture. That implication is
  `fpbs-critical-l2-implies-nonuniqueness`, imported by
  `fpbs-critical-l2-criterion-reference`. The hypothesis is Hutchcroft's own
  conjecture, strictly stronger than the present goal, and is recorded here as
  `fpbs-nonamenability-bounds-critical-connectivity-operator`.
* *The cost route.* Lyons, arXiv:1109.5418, Section 1: a finitely generated
  group that does not have fixed price with cost one has a nonuniqueness phase
  on every one of its Cayley graphs
  (`fpbs-non-fixed-price-one-has-nonuniqueness`). Lyons writes the proof for
  **site** percolation and remarks that essentially the same proof applies to
  bond percolation; that remark, not a separate written proof, is what carries
  the theorem into the bond statement above. Consequently the only case this
  route leaves is `fpbs-fixed-price-one-percolation-kernel`, nonamenable
  groups of fixed price one, and a counterexample to this goal would have to
  come from that class.

**Decomposition supplied by the archive and subsequent work.** Eight live routes
target this claim; every one of them is conditional on an OPEN estimate, and
none asserts more. Two further routes are recorded and dead:
`fpbs-dead-inverse-laplacian-expansion`, killed by
`fpbs-inverse-connectivity-matrix-not-laplacian` (the four-cycle gives a
positive off-diagonal entry of the inverse), and
`fpbs-dead-uniform-tight-routes-contradiction`, killed by
`fpbs-cost-one-routes-cannot-be-uniformly-tight` and
`fpbs-quantitative-routing-tail-bound`.

* `fpbs-benjamini-schramm-two-cost-cases` splits on whether the group has
  fixed price one: the negative case is closed by Lyons, the positive case is
  the open kernel `fpbs-fixed-price-one-percolation-kernel`.
* `fpbs-universal-pivotal-route` asks for the uniform near-critical linear
  pivotal budget `fpbs-pivotal-budget-universal` and combines it with the
  proved conditional implication `fpbs-pivotal-budget-implies-nonuniqueness`.
* `fpbs-universal-integrated-pivotal-route` weakens that to
  `fpbs-pivotal-nonconcentration-universal`, which forbids the sensitivity
  mass `-log rho` from concentrating in every right-neighbourhood of `p_c`.
* `fpbs-universal-integrated-sensitivity-route` weakens it again to the
  integrated form `fpbs-integrated-sensitivity-universal`.
* `fpbs-universal-pivotal-rate-contradiction-route` uses the exponential
  version: a collapsed window forces pivotal spikes of exponential order, so
  any genuinely subexponential upper growth rate
  (`fpbs-universal-subcritical-pivotal-growth-rate`) contradicts it via
  `fpbs-collapse-exponential-pivotal-spikes`.
* `fpbs-universal-dyadic-route` goes through the operator side: the dyadic
  size-weighted estimate `fpbs-critical-dyadic-projection-estimate`, the
  proved comparison `fpbs-dyadic-projections-bound-connectivity`, and the L2
  criterion.
* `fpbs-universal-connectivity-operator-route` records the assessment's own
  preferred finishing theorem: nonamenability bounds the critical connectivity
  operator, plus the L2 criterion.
* `fpbs-universal-optimistic-certificate-route` combines the established
  query strong converse and the sound optimistic search with the OPEN
  construction `fpbs-universal-optimistic-certificate-budget`. That
  construction must supply subexponential connection success below the
  information budget under hypothetical collapse. This puts the missing
  algorithmic estimate on Cairn's frontier, rather than only in prose.

Special cases proved inside the archive are `fpbs-sc-percolation-family` and
`fpbs-ew-window`, an explicit interval for a constructed family. They are
individual geometries, not steps toward the quantifier.

**Refutation doctrine.** A counterexample is not a route into this goal. It
lands as an ESTABLISHED negation claim,
`fpbs-benjamini-schramm-counterexample-exists`, presently an OPEN claim with
its own `## Attempts`; only when that claim is established does this goal take
`refuted_by: [fpbs-benjamini-schramm-counterexample-exists]`. By Lyons the
witness would have to be a nonamenable group of fixed price one, so it would
*satisfy* `fpbs-fixed-price-universal` for its own group rather than
contradict it.

**Decision note, 2026-09-09.** The user forwarded the closing priority verdict
of the archive's session
(`research/artifacts/fpbs/docs/priority-assessment-2026-09-09.md`). This goal
is the PRIMARY affirmative target and Fixed Price is the class-level one. The
stated reasons: the randomness here is prescribed by one model rather than
being an infimum over all measurable graphings; the conclusion is a strict
separation, so a finite bound with a graph-dependent constant suffices and
neither threshold, exponent nor universal gap has to be computed; and several
distinct geometries already deliver the separation, which suggests looking for
their common mechanism. The assessment is explicit that a clean sufficient
condition is not a solved difficult part, and that
`fpbs-nonamenability-bounds-critical-connectivity-operator` is a stronger
conjecture than this goal, not a consequence of nonamenability.

**Cross-links outside the fpbs region.** The cost half of this problem shares
its Gaboriau input with the repository's treeability nodes; see the
cross-links recorded on `fpbs-fixed-price-universal`. There is no percolation
content in that region.

## Attempts

* **Derive nonuniqueness from the critical Bernoulli law plus soft
  supercritical axioms (2026-09-17).** The idea was to feed critical-phase
  information (sharpness, no critical percolation, the critical L2 bound) into
  axioms that hold for every monotone invariant family: invariance,
  ergodicity, insertion tolerance, and continuity of `theta` at `p_c`.
  **Where it dies:** `fpbs-soft-collapse-iff-invariant-sparse-spines` builds
  a monotone invariant ergodic insertion-tolerant family on the Cayley graph
  itself. It equals Bernoulli for all `t <= p_c` and has a unique infinite
  cluster for every `t > p_c`, with `theta -> 0`. The construction runs
  whenever invariant sparse spines exist, for example over any surjection to
  `Z` with finitely generated kernel. That includes `T_3 x Z`, hyperbolic
  fibred 3-manifold groups and `F_2 x Z`, all of which have a genuine window.
  On the hyperbolic ones `||T_{p_c}||_{2->2} < infinity`, yet the family has
  `||T_t||_{2->2} = infinity` for every `t > p_c`. So the continuation step
  from `p_c` to `p_c+eps` must use a supercritical Bernoulli property the
  family lacks: product structure (Russo, BK), possibly Harris--FKG or deletion
  tolerance. Extending the obstruction to every fixed-price-one group is
  exactly the invariant-spine question.

* **Quantify global pivotals before passing to finite balls (2026-09-12).**
  `fpbs-global-pivotal-tail-at-uniqueness` proves exponential global
  connection-pivotal tails, uniform in both endpoints at each fixed
  uniqueness parameter, by exact bridge-closing surgery. The new
  `fpbs-pivotal-volume-defect-criterion` proves that finite-ball counts
  eventually agree almost surely with the global count and identifies
  convergence of conditional means with uniform integrability of the
  nonnegative boundary-bypass excess. These strengthen the dangling-bridge
  input. The live growth route still needs both near-critical control of
  the constants and uniform finite-volume excess bounds; almost-sure
  stabilization supplies neither estimate.

* **Final thinning, free-energy, and subgroup checks (2026-09-10).**
  Sections 7--9 of `docs/direct-bs-new-results.md` record the remaining
  follow-ups. Thinning bounds the probability of short connections from
  above; the available detour theorem assumes the OPEN L2 threshold
  separation. Free-energy regularity does not directly detect mergers
  of infinite clusters, and finite-ball mean cluster counts need not
  converge to the infinite rooted free energy. The subgroup-relativization
  theorem's exclusion of uniqueness at p_u explicitly permits zero
  infinite clusters. None of these checks discharges a root premise.
  After three consecutive unsuccessful attempts the session research goal
  was marked blocked; the mathematical claim remains OPEN, not refuted.

* **Test two-cluster and intrinsic-growth inputs (2026-09-10).**
  Sections 5--6 of `docs/direct-bs-new-results.md` retain the finite-cluster
  restriction in the two-ghost inequality and prove the exact order of
  limits for two large distinct clusters in free finite volumes. A regular
  tree shows that those limits cannot be exchanged. Universal small
  intrinsic growth near criticality also gives no contradiction to
  uniqueness without a bound on connecting-path lengths; the stronger
  growth results assume the still-OPEN L2 condition. No root premise is
  discharged by these checks.

* **Use the September weighted-isoperimetry theorem (2026-09-10).**
  Hartarsky--Severo--Teixeira, arXiv:2609.07768v1, concerns percolation
  existence, including a different Benjamini--Schramm question about
  p_c<1. `fpbs-critical-quotient-small-profile-obstruction` shows its
  profile hypothesis fails for weak sprinkling on the actual critical
  quotient because infinitely many singleton cells remain. Section 3 of
  `docs/direct-bs-new-results.md` also identifies exactly what exterior
  wiring adds: connections between distinct infinite clusters. Its
  finite-volume connectivity estimate therefore cannot be read as a
  free two-point bound without an additional argument. The August
  cluster-graphing note arXiv:2608.06644v1 supplies a new exposition of
  critical finiteness, not a right-neighbourhood nonuniqueness theorem.

* **Track growth and mergers separately (2026-09-10).**
  `fpbs-cluster-contact-merger-balance` gives an exact finite-state
  balance: quotient triangles create parallel contacts and subsequent
  mergers remove them. However,
  `fpbs-contact-dispersion-sign-obstruction` shows that the proposed
  effective-neighbor statistic has opposite initial drifts even on two
  nonamenable Cayley graphs of the same degree. A merger between other
  clusters can lower the root statistic without growing its cluster.
  The calculation supplies no near-critical sign, infinite-volume
  moment control, or implication to threshold separation. See
  `docs/cluster-contact-mergers.md` for the exact identities and scope.

* **Compare adaptive exploration transcripts (2026-09-10).**
  `fpbs-adaptive-exploration-relative-entropy` gives exact information
  cost k(q,c)E_q N for fresh edge queries. Combined with critical spectral
  decay and the fixed-supercritical finite-cluster tail theorem,
  `fpbs-uniqueness-exploration-query-lower-bound` forces conditional
  query cost at least order (q-c)^(-2) per random-walk step under
  uniqueness. **What remains:** a target-directed balanced exhaustive
  search with a strictly smaller proved cost under hypothetical collapse.
  Breadth-first search may have exponential cost in walk length, so its
  finite correctness tests do not provide this upper bound. This is a
  new necessary condition and attack direction, not a completed route.
  The follow-up `fpbs-unit-target-search-ellipse-bound` controls where
  unit-weight search queries edges, but the ellipse can grow exponentially
  with open-path excess. `fpbs-target-search-geodesic-tie-calibration`
  shows unit-weight insertion-order search can already be quadratic in
  distance when all edges are open; weights greater than one avoid that
  particular failure. The censored pilot in `search-geometry.md` supports
  investigating the latter schedules, without providing the needed
  expected-cost bound or a phase determination.
  The further obstruction `fpbs-closed-wall-forces-exponential-search`
  rules out a deterministic polynomial detour bound even for stronger
  target weights. However, `fpbs-bernoulli-wall-branch-budget-summable`
  proves that one family of wall/branch lower certificates has uniformly
  finite expected sum: charging only closed walls and importing an
  all-open volume is invalid. The actual conditional expected-query
  upper bound remains unproved; see `search-barriers.md`.
  The sharpened `fpbs-bounded-query-connection-strong-converse` now
  shows that below the information budget, successful certificates are
  exponentially unlikely. The follow-up
  `fpbs-uniqueness-query-quantiles-and-tube-width` rules out explaining
  the cost purely by rare expensive searches and gives a necessary
  walk-tube width. A weaker sufficient construction would be a capped
  search below that budget with subexponential success under collapse;
  it would not need to decide every connection. Section 5 of
  `query-strong-converse.md` states this still-unproved construction
  precisely. Neither uniqueness nor the new estimates supplies it.
  A finite-branch accounting shortcut for the current priority search
  is also insufficient: Corollary 1.1 of `search-barriers.md` shows
  that its exponential wall obstruction already has uniform positive
  expansion and an open four-cycle through every open edge. The missing
  estimate must control exploration in the part with no bridges, not
  just the sizes of finite dangling pieces.
  A different candidate, `fpbs-optimistic-search-certified-growth`,
  replans shortest paths using only known closed edges and certifies
  a growing tree. `fpbs-optimistic-search-linear-wall-cost` proves
  that it crosses the same wall in exactly 5m+4 queries, overcoming
  that schedule-specific obstruction. The next missing estimate is
  a Bernoulli bound on the certified vertices it explores, with no
  substitution of full ball volume for walk length; see Section 5 of
  `optimistic-search.md`. The finite pilot does not supply this estimate.

* **Contract the critical clusters and sprinkle independently (2026-09-09).**
  `fpbs-critical-quotient-sprinkling` preserves the exact conditional bond
  law, infinite-component counts, and a uniform weighted expansion bound.
  `fpbs-critical-quotient-palm-moments` supplies the correct unimodular
  root reweighting: quotient degree has finite first moment but infinite
  second moment. **Where the simple argument dies:** the degree-biased
  exploration mean is infinite, and no independent branching comparison
  is justified. `fpbs-weighted-expansion-allows-zero-uniqueness` separately
  shows that expansion alone allows uniqueness for every positive
  parameter. Its layered graph has no unimodular root law, so it does
  not refute an argument retaining the true critical quotient.
  However, `fpbs-unimodular-critical-quotients-can-have-zero-pu` uses the
  published Angel--Hutchcroft example to show that adding unimodularity,
  finite mean mass and independent sprinkling still does not suffice.
  The unresolved task needs further structure inherited from the FIXED
  Cayley graph; the moment calculation is not a proof of nonuniqueness.
  `fpbs-critical-quotient-environment-gap` now retains one such property:
  the stationary quotient environment inherits the original Bernoulli
  spectral gap. However, `fpbs-quotient-sprinkling-spectral-atom` shows
  that applying this gap to connectivity still permits a small
  uniqueness atom at 1. That comparison does not close the argument.

* **Bound pivotal edges rather than route lengths (response 4,
  `creative-branches.md`, Sections 1.1--1.4).** The finite-volume Russo
  identity `d/dp log a_{n,R}(p) = E_p[N_{n,R} | E_{n,R}]/p` is exact, and a
  uniform bound `E_p[N|E] <= Cn` on `[p_c,p_0]` uniformly in `R` gives
  `a_n(p) <= [rho (p/p_c)^C]^n`, contradicting the FKG lower bound
  `theta(p)^2` that uniqueness would force. The earlier routing obstruction
  does not block this: the bridgeless model on `T_{2r} x Z` has arbitrarily
  long replacement routes and zero pivotal edges. **Where it dies:** the
  exploration run of responses 5--7
  (`docs/exploration-run-research-note.md`, Section 4) builds bounded-degree
  recursive networks `J_k` whose terminals are *adjacent* and whose
  conditional pivotal count grows like `0.0228 k` at a fixed parameter, with
  connection probability staying near `0.992`. Neither adjacency, bounded
  degree, nor rare conditioning controls the count, and a nonamenable
  nontransitive augmentation preserves the obstruction. The successful cases
  are cacti (constant `1+e^(-2)`, optimal) and block graphs, both of which
  have no multiscale cycle overlap.
* **Integrate the sensitivity instead of bounding it pointwise (response 8,
  `exploration.md`, Propositions 2--4).** Only `B(epsilon) < -log rho` is
  needed, and the whole-interval budget `M_{n,R}(1) -> -log rho` is already
  known, so the issue is location rather than total mass. **Where it dies:**
  Proposition 4 shows a collapsed window forces exactly `-log rho` into every
  interval `(p_c, p_c+epsilon)` while each fixed-`n` quantity tends to `0` as
  `epsilon` decreases. The two limits do not commute and no uniformity is
  proved, so the criterion is a reformulation of the collapse, not an
  exclusion of it.
* **Force a contradiction from the exponential scale of the spike (response 9,
  `spectral-spike.md`, Sections 4--7).** Theorem 6.1 proves that collapse
  requires conditional pivotal counts of order `n exp(alpha n)` for every
  `alpha < lambda_0/2`. **Where it dies:** Section 6 states that (6.2) is not
  a contradiction, since the witnessing radius `R_n` is unbounded and
  `N_{n,R} <= |E(B_R)|` permits that growth; the needed upper estimate (6.5)
  is unproved. Section 7 supplies the reason for pessimism: a monotone FIID
  partition model on the same graph reproduces the whole spectral jump,
  including a logarithmic-derivative peak at exactly rate `lambda_0/2`, so no
  argument using only the spectral decomposition can exclude the scenario. The
  atom of mass `theta(p)^2` at `1` in the uniqueness-phase decomposition (4.4)
  can be arbitrarily small and still dominate long-time sampling.
* **Prove the dyadic operator estimate (response 4, Section 2.2; response 8,
  Sections 3--4).** On regular trees the size-shell cluster-averaging
  projections satisfy `||Q_N|| asymp N^(-3/2)`, with an exact closed formula,
  so the summability that would bound `T_{p_c}` holds there with room to
  spare. **Where it dies:** Theorem 6 of `exploration.md` builds a group
  equivariant factor of iid on the nonamenable graph `T_4 x Z` with all
  clusters finite, infinite susceptibility, and divergent dyadic sum. So
  nonamenability, critical-style finiteness and FIID admissibility do not
  imply the estimate; some property specific to independent bond percolation
  must be used. A root-overlap bound is a trace moment and not an operator
  norm, so it cannot substitute.
* **Use cost (Lyons).** Closed on the non-fixed-price-one side and open on the
  other; see `fpbs-fixed-price-one-percolation-kernel`, whose `## Attempts`
  records why the quantitative cost bound of response 1 degenerates to
  `0 <= 0` under threshold equality.
* **Pass to finite expander approximants and read `p_u` off a giant-component
  uniqueness window (2026-09-17).** The idea was to prove a finite-graph
  statement on large-set expander graphs `G_n` converging locally to the
  Cayley graph and take the limit. **Where it dies:**
  `fpbs-expander-approximant-giant-data-is-glued`.
  (A) By Alimohammadi--Borgs--Saberi Theorem 1.1, `|C_2|/n -> 0` at every `p`,
  so the window is empty even for random regular graphs converging to `T_d`.
  (B)/(C) Every bounded-separation connectivity or MST observable converges to
  the glued/wired law, in which two infinite clusters count as connected.
  (D) The only finite observable that sees `p_u` is the two-scale defect
  `lim_R lim_n s_n(p,R)`. It equals the distinct-infinite-cluster integrand of
  `fpbs-msf-excess-equals-nonuniqueness`, so the scale shift is an equivalence
  with no new estimate.
* **Close the sw-008 loophole with finite energy and FKG (2026-09-17).** The
  idea was that a contradiction from `p_u = p_c` might still follow from the
  soft supercritical toolbox once deletion tolerance and Harris–FKG are added
  to (S1)–(S4). **Where it dies:**
  `fpbs-finite-energy-fkg-collapse-over-central-z2-slabs`. Every Cayley graph
  of a nonamenable group with a central `Z` inside a `Z^2` carries a
  collapsing family with all of these properties. The spine is built from
  thinned amenable slabs, each keeping only its Burton–Keane giant, joined by
  all-or-nothing connectors that recur along the central direction.
  `F_2 x Z` has a window for some generating set. So the continuation step
  from `p_c` to `p_c + eps` must use one of four things: independent
  increments (BK, Russo, sprinkling, differential inequalities), mixing,
  uniform finite energy, or FIID/cost structure. The last is useless on this
  fixed-price-one class.
* **Mixing, uniform finite energy and FKG (2026-09-17).** This asks whether
  the three remaining soft properties force a window. **Where it dies:**
  `fpbs-fiid-uniform-finite-energy-fkg-collapse-family`. Every Cayley graph in
  the same class carries a collapse family with all of these properties at
  once:
  * it is FIID, hence mixing of all orders;
  * every edge has conditional probability in `[t, t+(1-t)q]`;
  * it is Harris–FKG and contains `xi_t`.

  The spine consists of iid thin planar sticks at infinitely many scales,
  thinned by independent edge marks. The sticks are glued across scales by
  Harris and across cosets by recurrence along the central direction.
  Uniqueness comes from indistinguishability with marks. Of the four
  ingredients listed above, only independent increments of the product law
  above `p_c` remain: BK/Reimer, Russo, and upper-bound differential
  inequalities.
* **Intrinsic-radius kernels: BK in the radius, not in the parameter
  (2026-09-17).** Route `fpbs-universal-intrinsic-l2-rate-route`.
  - **Established part** (`fpbs-intrinsic-l2-rate-closed-zero-set`). Define
    `T^(R)_t(u,v) = P_t(d_omega(u,v) <= R)`. By BK,
    `T^(R+R') <= T^(R) T^(R')` entrywise. So the rates
    `Lambda(t) = inf_R R^(-1) log ||T^(R)_t||_(2->2)` and
    `lambda_1(t) = inf_R R^(-1) log E_t|B^int_R|` are infima of continuous
    functions. They are therefore upper semicontinuous and right-continuous.
    Sharpness puts `[0,p_c)` in their zero sets, and the zero sets are closed,
    so both rates vanish on `[0,p_c]` on every nonamenable Cayley graph, with
    no critical `l2` input. A linear chemical stretch constant `K` at `t`
    gives `Lambda(t) >= log(gr)/(2K)`. So the stretch constant diverges at
    `p_c+` universally.
  - **Open side.** A chain of sufficient conditions, each stated only for
    `t > p_u`: (UCS) `fpbs-uniform-chemical-stretch-above-pu` implies (IL2)
    `fpbs-intrinsic-l2-rate-bounded-below-above-pu`, which implies (IL1)
    `fpbs-intrinsic-growth-rate-positive-at-pu`, which implies `p_c < p_u`.
    (UCS) and (IL2) can fail on graphs that have a window.
  - **Where it stops.** (UCS) needs linear chemical distance in the uniqueness
    phase, which is not available on general nonamenable graphs (there is no
    Antal--Pisztora renormalization). It also needs a merge-scale estimate at
    `p_u+`.
  - **Class killed.** Arguments that give uniform stretch above a threshold
    `q` from inputs that `q = p_c` also satisfies die at item 6 of the
    established claim.
* **Rate-based continuation and product structure above `p_c` (2026-09-17,
  w3-123).** The rate step was to choose `n(t)` so the spine density decays
  fast, and to show that `theta` and local laws match Bernoulli. That is
  already (H3)/(H4) of `fpbs-sharp-dominating-collapse-over-sparse-spines`.
  The new node `fpbs-quenched-bk-russo-collapse-operator-gate` pushes the
  obstruction to product-structure tools. The same family is:
  * a quenched product measure given its spine environment, so Harris-FKG,
    BK-Reimer and Russo hold for every environment;
  * annealed Russo off a countable jump set;
  * exact annealed independent sprinkling;
  * BK at bounded range up to `f(t)`.

  It still collapses on graphs with `||T_{p_c}|| < infinity`, for example
  hyperbolic mapping tori. **Where it dies:** the one product input it lacks
  is the annealed operator inequality (G). Its entrywise form is
  `dT <= C T J T` plus jump atoms `m_k T J T`, with `C` integrable and
  `sum m_k` finite. Theorem 2 there integrates (G) with atoms from
  `||T_{p_c}||` to a window. So quenched diagrams must average to bounded
  multiples of `T J T`, uniformly in volume. The node proves only that
  interval factorization (a) or jump factorization (b) fails. Deciding which
  one fails is the next step.
* **Worst-pair connectivity rate, weaker than the sphere-rate kernel
  (2026-09-17, belief breaker).**
  - **Established side.** `fpbs-worst-pair-connectivity-rate-kernel` has an
    import-free proof using Harris-FKG and Fekete. The rate
    `gamma(p) = lim -(1/n) log min_(v in B_n) tau_p(o,v)` exists and is
    nonincreasing and left-continuous. Uniqueness forces `gamma = 0`, and
    `g(p) >= log gr - gamma(p)`. Hence
    `(EG) => (G) => (K') [g(p) < log gr] => (K) [gamma(p) > 0] => p_c < p_u`,
    each at one `p > p_c`.
  - **Belief change.** The two last-missing sphere-rate holes (G) and (EG) are
    strictly stronger than needed. On `T_d`, (K') and (K) hold on all of
    `(p_c,1)`, while (G) holds only on `(p_c,1/sqrt(d-1))`. So an obstruction
    to (G) near `p_c` does not threaten the sphere route. The route
    `fpbs-bs-via-worst-pair-connectivity-rate` dominates
    `fpbs-bs-via-sphere-two-point-rate`.
  - **Where it stops.** The OPEN kernel is
    `fpbs-worst-pair-connectivity-rate-positive-above-pc-universal`.
    - Hutchcroft's bound `kappa_(p_c)(n) <= gr^(-n)` gives
      `gamma(p_c) >= log gr` (recalled, not load-bearing). So a collapse must be
      a jump of `gamma` of size at least `log gr` at `p_c+`.
    - Finite-radius certificates bound the supermultiplicative `kappa` only
      from above.
    - The missing inputs are expected extrinsic growth of infinite clusters
      strictly below `gr`, and a subexponential finite-cluster susceptibility,
      at one `p > p_c`.
* **Continuous spine activation (2026-09-18, w5-123).** This settles the
  (a)/(b) question left by `fpbs-quenched-bk-russo-collapse-operator-gate`.
  `fpbs-continuous-activation-collapse-family` gives a collapse family, with
  the same (S1)-(S4) and (H1)-(H5), in which spine edges switch on one at a
  time, at continuously distributed times. The spines are interpolated
  through invariant geodesic forests with product-of-uniform levels.
  - Every quenched jump is a single edge of weight at most `1`.
  - Every local annealed probability, and every `T^Lambda`, is absolutely
    continuous in `t`, so there are no annealed jump atoms.
  - Collapse families do not need infinite total jump weight. However, the
    quenched density must exceed `p_u` somewhere just above `p_c`
    (Proposition 3 there).

  **Where it dies:** (G) still fails, now in its density term alone. The
  ratio `dT^Lambda/dr : T^Lambda J T^Lambda` is integrable for each fixed
  `Lambda`, but not uniformly in `Lambda` (non-equicontinuity in volume). So
  the jump estimate (b) is not load-bearing. Next: split the density into the
  off-spine Russo part and the activation part, and decide whether the Russo
  part alone factorizes against `T J T`.
* **Annealed pivotal factorization and the reduced gate (2026-09-18,
  w6-123).** `fpbs-annealed-pivotal-factorization-off-spine-bridges`: in any
  quenched product over a label-independent environment, the off-spine Russo
  part satisfies `R <= T J beta + beta J T <= 2 T J T` uniformly in `Lambda`,
  up to pivotals that bridge two pieces of `Z ∩ Lambda`. The reason is that
  off bridges one separated cluster avoids the spine, so it is a pure Bernoulli
  cluster and annealing factorizes. In spine-augmented volumes `Lambda ∪ Z_t`
  there are no bridges, since the spine is connected. There
  `D^R <= 2 (t-s) X J X`, and the activation part is at most the explicit
  kernel `beta_s (S_t - S_s) beta_s`, with `S` the spine two-point function.
  `fpbs-spine-increment-activation-gate` reruns the Bihari gate over this
  exhaustion, with an atomless right-endpoint measure. So (G) reduces to the
  single fully annealed inequality (AG*): `beta (S_t - S_s) beta <= kappa_A X J X`.
  Every collapse family over a connected spine grown from `∅` violates it,
  the continuous-activation family included.

  **Where it dies:** the Russo part is not the obstruction. The whole failure
  is the Bernoulli-sandwiched spine increment. Heuristically this is
  `∫ dS/S = infinity`, because `S_{p_c} = 0`. Next: prove the log law
  `kappa_A((s,t]) >= c log(m(t)/m(s))`, and identify an invariant input that
  forces (AG*).
* **The log law for volume-uniform activation gates (2026-09-18, w7-123).**
  `fpbs-volume-uniform-activation-gate-log-law`: test the activation gate on
  two far-apart edges `{u,w}`, `{v,w'}`. There `D^A(u,v) >= s^2 ΔPsi` and
  `X J X(u,v) <= 4 mu Psi(t)`, where `Psi` is the probability that the spine
  meets both edges. A spine vertex at distance `4` gives `Psi(y) >= m(y)/d^4`.
  Chaining intervals on which `m` grows by the factor `4 d^4` gives
  `kappa_A((s,t]) >= c log(m(t)/m(s)) - c'` for any gate holding over all
  two-edge volumes. This covers (AG), (AG*) and the full gate. It holds for
  every connected invariant spine with continuous density, with no collapse
  or critical-L2 input.

  **Where it dies:** every volume-uniform activation input dies at the birth
  of any spine (`kappa_A = infinity` near `s*`), whether or not the family
  collapses. So the failure is not evidence about uniqueness. A correct input
  must be exhaustion-specific. Open: the log law along a fixed exhaustion,
  where `X J X` carries unbounded spine-routed mass.
* **The exhaustion norm law (2026-09-18, w8-123).**
  `fpbs-exhaustion-activation-gate-norm-law`: run Theorem 1 of the reduced
  gate in one exhaustion volume `W` at a time. The spine forces
  `||X^W_t|| >= m(t)^2 |W|` (it is connected). First/last-spine-vertex BK
  gives `||X^W_s|| <= B + B^2 m(s)|W|`, with `B = ||T^Bern_{t_1}||` finite
  below `p_{2->2}`. So each volume charges a fixed mass `c_0` to the
  density window `[1/|W|, sqrt(A/|W|)]`. Summing over volume scales gives
  `kappa_A = infinity` at every spine birth, along every exhaustion. The rate
  is log-log in general and log under decorrelation.

  **Where it dies:** the exhaustion form of (AG), and of (AG*) and the full
  gate, fails for every connected invariant spine born from `∅` when
  `p_c < p_{2->2}`, whether or not the family collapses. A sparse exhaustion
  lowers the rate but not the divergence. Activation gates of the form
  `D^A <= kappa X J X` are therefore dead as a separator of uniqueness.
  Surviving: inputs not bounded by the norm of `X J X`, and the Br route
  (`Br <= C T J T` over plain volumes).
* **The Br route on path volumes (2026-09-18, w9-123).**
  `fpbs-percolation-spine-path-bridge-ratio-criterion`. On a chordless
  path, for any environment, `Br/TJT = gamma_n/(r D_n)`. Here `gamma_n` is
  the `r^N`-tilted interior-gap density and `D_n = TJT/(n T)` measures the
  exponential-scale decorrelation of spine coverage.

  For the Z^2 percolation spine, a three-edge bypass deletion with FKG gives
  `c theta/D_n <= Br/TJT <= 1/(r D_n)`. So on paths the Br route is exactly
  `inf_n D_n > 0`.

  Importance-sampled Monte Carlo (supercritical `p' in [0.52, 0.85]`,
  critical proxies down to `theta ≈ 0.45`, and two-route rectangles) gives
  the following:
  * `Br/TJT <= 0.5` throughout;
  * the ratio is bounded in `n` for each fixed spine;
  * as the spine thins, `gamma` stays flat, while `D_n` drops below its
    geometric value and carries all of the growth (effective exponent
    about `0.8` in `1/theta`).

  The second route adds nothing. The heuristic prediction is
  `sup_n Br/TJT ≍ theta^{-48/53}`.

  **Where it stands:** there is no bridge-driven failure at bounded density.
  Near spine birth, `C(r)` must diverge, at least like `theta/D_n`. The open
  input is the attachment quasi-multiplicativity
  `g(n) <= C theta^{-1} g(k) g(n-k)` of the tilted cluster.
* **Folded paths kill the plain-volume Br route (2026-09-18, w11-123).**
  `fpbs-hairpin-paths-break-uniform-bridge-ratio`. Every environment has
  `n D_n >= 2`, so `Br/TJT <= (n-2)/(2r)`: linear order is the worst case.

  That order is attained. Take the column environment: all vertical edges,
  plus each horizontal edge whose three stacked iid Bernoulli(q) labels are
  not all 0. It is a connected, `Z^2`-invariant, range-1 monotone factor of
  iid with `theta = 1`. On a hairpin path with two arms two rows apart, it has
  closed forms: `Br/TJT >= c(r,q) n` and `K_n >= kappa^{n/2-1}` with
  `kappa > 1`. A straight path in the same environment has
  `D_n = lambda + 1/lambda` and `K = 1`.

  **Where it dies:**
  * `Br <= C(r) TJT` uniformly over plain volumes;
  * any geometry-free bound `K <= C/theta` on multi-run patterns;
  * lower bounds on `D_n` that use only FKG and supermultiplicativity.

  **What survives:**
  * Strict reduction (Theorem 3): for finite-range monotone environments,
    the fold width `w_R` of the path gives `Br/TJT <= 1/(r lambda_min^{2w})`
    and `K <= pi_+^{-2w}`. So geodesic paths are safe.
  * Box exhaustions.
  * For the percolation spine, Monte Carlo shows the same fold excess at a
    small rate, about 0.0024 per column at `p' = 0.55` (Conjecture 5, open).
    The next step is the multi-run `K` bound for the spine on geodesic paths,
    with spine decorrelation in place of finite range.
* **Untilting the path bridge ratio (2026-09-18, w10-123).**
  `fpbs-path-bridge-ratio-untilted-coverage-decorrelation`. Expand `r^N`
  over covered subsets `S`. The bridge mass and the gap-split part of `TJT`
  then carry the same weights, so for every environment and every `r`,
  `Br/TJT <= K`. Here `K` is the untilted ratio
  `max P(S ⊆ Z) / (P(S^- ⊆ Z) P(S^+ ⊆ Z))`, taken over patterns split at one
  missing edge. Also `D_n >= (1-2/n)/K`.

  For Bernoulli spines on any graph and any target, a last-exit union bound
  with FKG gives `K <= 2/theta` on patterns with one run on each side. This
  yields the requested one-arm quasi-multiplicativity
  `g(n) <= 2 theta^{-1} g(k) g(n-k)` for **every** `k`, and
  `limsup_{r->0} Br/TJT <= 2/theta` uniformly in `n`.

  **Where it stands:** the open kernel is `K <= C/theta` on multi-run
  patterns, where runs on one side can reach the target through the other
  side. The computation (`n = 16, 64`, `theta` from `0.89`
  down to `0.48`) gives `K` growing like `1/theta`, with `K theta` between
  `0.64` and `0.93` for every pattern. Even with `C(r) ~ 1/theta(r)`, the Br
  route closes the Russo-plus-bridge part of (G) only when
  `∫ dr/theta(r) < infinity` at the spine birth. That holds for a spine born
  with exponent `< 1` (the Z^2 percolation spine has `5/36`), and fails, with
  a log divergence, for linear birth.
* **Multi-run decorrelation for the planar spine by dual circuits
  (2026-09-18, w12-123).**
  `fpbs-planar-spine-multirun-decorrelation-by-dual-circuits`. In `Z^2`, a
  declared-open run misses infinity exactly when a dual-open circuit
  surrounds it. Cut the dual edges at the Euclidean bisector of the two
  sides of the split. The half-plane events are then independent and do not
  see the other side's pattern. Harris returns to the one-sided events at
  the cost of circuits that leave the half-plane, and such a circuit around
  `x` must reach distance `delta(x)/2`. For every `p' > 1/2`, every chordless
  path and every pattern, this gives
  `K_n <= prod_x max(theta, 1 - psi(delta(x)/2))^{-1}`, with `psi` the
  exponentially decaying dual circuit tail.

  On geodesic paths, `K_n <= C(p')` uniformly in `n`, in the split and in the
  pattern. So `Br/TJT <= C(p')` and `inf_n D_n > 0` for all `r`: the path
  form of the Br route is proved at every fixed supercritical density. This
  is the percolation analogue of the fold-width Theorem 3, with the dual
  decay scale in place of the finite range. On hairpins the bound is
  exponential in the fold, the same order as Conjecture 5.

  **Where it stands:** `C(p')` is of order `theta^{-c xi}`, not `C/theta`,
  because Harris charges each vertex near the cut separately. The birth
  scaling that the gate integral needs, and non-planar graphs, remain open.
  The next step is an outermost-exiting-circuit decomposition near the cut.
* **Refuting the conjecture** is represented by
  `fpbs-benjamini-schramm-counterexample-exists`, not by a route into this
  goal.

* **Outermost-circuit / dyadic-RSW refinement of that chain (w13-123,
  2026-09-18): obstruction.** See
  `fpbs-bisector-split-chain-caps-at-inverse-theta-squared`. Every
  refinement of Step 4 only lower-bounds `Theta^±`, and the exact values
  are small.

  On the straight path with pattern `{e_{k-1}, e_{k+1}}`, every dual circuit
  around the cut leaves `L`. So `P(A^L) = P(B^R) = 1`, and
  `Theta^± = q(S^±) <= theta/p'`. The chain then outputs at least
  `p'^2/theta^2`, while the true value is `K <= 2/theta`.

  On sparse dyadic patterns, finger circuits cap `Theta^±` at
  `(1-c_0)^{#scales <= L(p')}`.

  The loss is in Step 1, which discards the shared arm. Monte Carlo at
  `M = 32, 64, 128` puts the true `K*theta` in `[0.78, 0.85]` on every
  dyadic pattern, so `C/theta` remains plausible.

  **Next:** either a Step 1 that keeps one shared arm (arm separation), or,
  for the gate alone, the bound `Theta^± >= c theta^{gamma/2}` with
  `gamma < 36/5`.

* **Polynomial lower bound for the bisector chain (w14-123, 2026-09-18).**
  See `fpbs-bisector-chain-is-polynomial-in-inverse-theta`. On the straight
  path, `Theta^±(S) >= Phi := P(D^-(U^-))` for every pattern, by monotone
  coupling. So `K(S) <= 1/Phi^2` holds uniformly, and `Phi` is one
  pattern-free event.

  `D^-(U^-)` is decided exactly: no point of the negative axis lies in a
  bounded face of the non-`L` dual blocks. Nested primal circuits in the
  left half-plane, one RSW factor per dyadic scale, give
  `Phi >= c L(p')^{-kappa}`. So `K <= C theta^{-gamma_0}`, which is
  polynomial and replaces the source's `theta^{-c xi}`. This is ESTABLISHED
  modulo RSW and Kesten scaling.

  The gate `gamma < 36/5` is equivalent to `zeta_Phi < 3/8`. Critical Monte
  Carlo at `n = 16..256` gives a fitted `zeta = 0.24`, a last local slope
  of `0.31(5)`, and `log Phi / log pi_n` between 1.5 and 1.9, against the
  gate threshold of 3.6. So the gate is favoured numerically, but not
  decisively, and it is OPEN rigorously: RSW constants alone cannot give
  it.

  The shared-arm Step 1 is needed only for the sharp `C/theta`.

  **Next:** prove `zeta_Phi < 3/8` via CLE_6 on the triangular lattice, or
  by comparison with the half-plane one-arm (`1/3`) or polychromatic
  two-arm (`1/4`) exponent. Then extend the circuits to geodesic paths.

* **Geodesic paths, and the gate reduced to one critical inequality
  (w15-123, 2026-09-18).** See
  `fpbs-geodesic-bisector-chain-polynomial-in-inverse-theta`.

  - **Theorem A.** On every monotone path, `Theta^± >= c L^{-kappa_1}`.
    The construction uses 64 linked circuits per dyadic scale in boxes of
    half-width `t/8`, and these boxes lie in the bisector half. So
    `K <= C theta^{-gamma_0}` holds for all geodesic paths, and with
    exponent `O(λ)` for `λ`-quasi-geodesics. Hairpins are still open.
  - **Theorem B.** The box event `D_n` is an exact face condition of edge
    walls and pinch (diagonal) walls of the wired cluster. It gives a
    linear-time evaluator with 0 mismatches against w14's block code.
  - **Proposition C.** `Phi(p') >= c · P_{1/2}(D_{C L(p')})`, obtained by
    FKG from the box event, an RSW circuit and a no-large-dual-circuit
    event. So the gate `gamma < 36/5` follows from the single critical
    inequality (H): `P_{1/2}(D_n) >= pi(n)^β` with `β < 18/5`
    (`zeta < 3/8`). This is ESTABLISHED modulo near-critical RSW and
    exponential decay.
  - **Numerics.** The critical Monte Carlo runs to `n = 2048` with 5,900
    samples. Local slopes are stable at `0.251(6)`, with no upward drift
    (w14's `0.31(5)` was a fluctuation), and the one-arm calibration gives
    `0.10 ≈ 5/48`. So `β_eff ≈ 2.4 < 3.6` and `gamma ≈ 4.8`.
  - **Refuted.** "Two half-plane arms imply `D`" is false (a pocket
    opening to the right).

  **Next:** prove (H). On the triangular lattice this is the CLE_6 wedge
  exponent of "no loop meets both the negative real axis and the imaginary
  axis", conjecturally `1/4`, which would give `gamma = 24/5`.

* **CLE_6 wedge route to (H) (w16-123, 2026-09-18): obstruction, and the
  correct target.** See `fpbs-cle6-hull-wedge-event-is-not-the-box-event`.
  Setting: triangular site percolation at `p = 1/2`, wired box `B_n`,
  boundary cluster `I_n`.

  The §3.4 CLE_6 loop event of
  `fpbs-geodesic-bisector-chain-polynomial-in-inverse-theta` is the *hull
  form* `H_n`: no hole of `I_n` meets both the negative axis `S_n` and
  `{x > 0}`. The box event `D_n` is the *circuit form*.

  - **Proved: sub-event.** `H_n ⊆ D'_n ⊆ D_n`, where `D'_n` is the
    pinch-wall proxy computed by `tri_d.c`.
  - **Proved: upper bound.** `P(H_n) <= 2 pi^+(n/2) = n^{-1/3+o(1)}`, via
    four-arc duality, which forces a black half-plane arm at the origin.
  - **Proved: pinch lemma.** No white circuit uses a step whose two
    common neighbours lie in `I_n`.
  - **Numerics (`tri_d.c`, 3000 samples).** `D'_n` has local slopes
    `0.267-0.306` for `n <= 512` (`0.270(17)` at `n = 512`), consistent
    with the Z^2 value `0.251(6)`. `P(0 ∈ I_n)` has slope near `5/48`, a
    sanity check. `H_n` has slopes `1.1-2`, with `P(H_256) ≈ 7e-4`.

  So the CLE_6 hull route cannot give (H); this is a numerical
  obstruction, since rigorously only exponent `>= 1/3` is known, against a measured value of at least about 1. The
  continuum object for `zeta` is filled-cluster outer boundaries
  (external perimeters, SLE_{8/3}-type), separated from the hulls by
  pinch passages. (H) remains OPEN.

  **Next:** prove `P(D'_n) >= n^{-zeta'}` with `zeta' < 3/8`. `D'_n` is a
  rigorous sub-event of `D_n`, so this would prove (H) on the triangular
  lattice. Candidate tools: an exploration along `S_n` that closes fjords
  at pinch (four-arm) points, or restriction/SLE_{8/3} estimates for
  external perimeters.

* **Restriction-wedge route to (H) (w18-123, 2026-09-18): refuted, and the
  FKG half-split is lossy.** See
  `fpbs-box-event-wedge-angle-law-refutes-restriction`. The pinch-wall
  event `D'_n(X_theta)` has a target wedge `X_theta = {|arg z| < theta}`,
  and `theta = pi/2` is the (H) case.

  - **Proved: floor.** `zeta(theta) >= 5/48` for every `theta`. The
    outer boundary of the filled black clusters at the origin is a
    white circuit that crosses the positive axis, so the event forces a
    black one-arm.
  - **Proved: half-split.** By FKG and a reflection,
    `P(D'_n) >= P(D'_n(X^+))^2` for the quadrant `X^+ = {x > 0, y >= 0}`.
    So `rho < 3/16` for the quadrant event implies (H), and
    `rho >= 5/48`.
  - **Refuted: the SLE_6-exploration/restriction bound.** Its slit-sqrt
    calculus gives `zeta(theta) = alpha(pi+theta)/(pi-theta)`, so
    `zeta(pi/2) = 3 zeta(0) >= 5/16`. SLE_{8/3} would give `15/8`, and
    the SLE_6 hull `1`.
  - **Numerics (`tri_wedge.c`, 6000 samples, n <= 256).**
    `zeta(0) = 0.149(4)` and `zeta(pi/2) = 0.256(6)`, a ratio of
    `0.58(2)`. The restriction law predicts `1/3`, and plain unslit
    covariance predicts `1/2`. With the measured `alpha`, the restriction
    law certifies only `0.447 > 3/8`.
  - **Numerics: half-split.** The quadrant exponent is
    `rho = 0.211(7) > 3/16`, so the half-split cannot close the gate
    either. The two halves are strongly correlated.

  **Next:** prove the widening inequality
  `P(D'_n(pi/2)) >= c P(D'_n(0))^2` (numerically `0.256 < 0.298`), and
  prove `zeta(0) < 3/16` for the axis-to-axis event `D'_n(0)`: no
  pinch-free non-`I_n` path from the positive to the negative axis, a
  two-boundary-arc event. Together these give (H).

* **Wedge K-arm reduction of the box events (w19-123, 2026-09-18): (H)
  reduced to one increasing quadrant-arm exponent, plus one decorrelation
  inequality.** See `fpbs-box-event-quadrant-k-arm-reduction`. A
  *K-path* is a path of wired-cluster (`I_n`) sites that may also jump
  to the far corner of a rhombus. A jump crosses only a pinch edge.

  - **Proved: two arms force the box events.** Two K-arms from the
    origin, one in each left quadrant, give `D'_n(pi/2)`. Two in the
    upper and lower half-planes give `D'_n(0)`. The proof is a Jordan
    crossing argument.
  - **Proved: FKG and reflection.** `P(D'_n(pi/2)) >= P(A_n(UL))^2`, so
    `alpha_Q < 3/16` implies (H).
  - **Proved: obstruction.** No FKG product of arm events can give
    `zeta(0) < 3/16`, since each factor lies in the one-arm event and the
    product is therefore at most `pi(n)^2 = n^{-5/24}`.
  - **Open: (CD).** (CD) says the two arms are conditionally independent
    given the one arm. With (CD), (H) needs only `alpha_Q < 23/96`, and
    (ii) needs only `alpha_H < 7/48`.
  - **Proved: duality identity.** Flipping the short diagonal of each
    checkerboard rhombus gives a triangulation, and the Hex lemma then
    gives `D'_n(0) ∩ {0 ∈ I_n} = A_n(UH) ∩ A_n(LH)` exactly.
  - **Numerics (`karm.c`, `n <= 512`, about 19000 samples).**
    `alpha_Q = 0.190(3)`, right at `3/16`, so the unconditional route is
    inconclusive. `alpha_H = 0.127(3)`, `zeta(0) = 0.145(4)`,
    `zeta(pi/2) = 0.265(7)`. The decorrelation ratios are
    `kappa_Q = 1.00-1.03` and `kappa_H = 0.99-1.00`, so the (CD) route
    closes (H) with margin 0.10 and (ii) with margin 0.03.

  **Next:** prove (CD) by decoupling the arm-arc events across scales
  under the incipient-infinite-cluster conditioning.

* **Exact half-plane decomposition of the axis box event, and why (CD_H)
  cannot come from soft tools (w20-123, 2026-09-19).** See
  `fpbs-cd-h-exact-decomposition-and-renewal-obstruction`.

  - **Proved: exact decomposition.** `D'_n(0) = U_n ∩ L_n` on every
    configuration, where `U_n` and `L_n` are increasing, exchanged by
    reflection, and say that there is no pinch-free non-`I_n` path from
    the negative to the positive axis in the upper or lower half-plane.
    Moreover `A_n(UH) = C_n ∩ U_n`.
  - **Proved: one-site flip.** `P(D'_n(0)) <= 2 P(D'_n(0) ∩ C_n)`, so the
    one-arm conditioning costs a factor at most 2.
  - **Proved: reformulation.** (ii) holds iff `U_n` and `L_n` beat FKG by
    `n^{2 alpha_H - 3/16 + eps}`, that is, iff the (CD_H) loss is
    `delta_H < 7/24 - 2 alpha_H` (about 0.037). (CD_H) holds iff
    `zeta(0) <= 2 alpha_H - 5/48`.
  - **Obstruction, and a dead route.** An independent-scales product model
    has every structural property: FKG, reflection, the flip, and exact
    quasi-multiplicativity. It has FKG gain 1 and `kappa = n^{-0.415}`. So
    arm separation plus quasi-multiplicativity under one-arm conditioning
    cannot prove (CD_H), or even (ii). Exact enumeration at `n = 3` gives
    `kappa_H = 0.999969 < 1`, so conditional positive association fails.
  - **Numerics.** `delta_H` is about 0.002, against a threshold of 0.037.

  **Next:** prove `P(D'_n(0)) >= n^{-3/16+eps}` for the single increasing
  event `U_n ∩ L_n`, using lattice-specific input. The candidates are the
  SLE6 slit-separation exponent of the white Γ_n clusters (predicted
  `7/48`) and a quantitative per-scale arm-sharing lemma.

* **Winding law for the slit events and the rotation reduction (w21-123,
  2026-09-19).** See `fpbs-slit-winding-law-and-rotation-reduction`.

  - **Proved: winding law.** Let `E0` be the local event that the step
    `(0,0)(1,0)` is not a usable white step. On `E0`, no white circuit
    winds around the slit point `z0 = (1/2,0)`. So each pinch-free white
    component carries an argument range `J_W`. Then `U_n` fails iff some
    `J_W` contains a cell `[2kπ,(2k+1)π]`, and `D'_n(0)` fails iff some
    `J_W` contains a cell `[kπ,(k+1)π]`. Sampling up to `n = 256` gives
    zero violations.
  - **Proved: sandwich.** `W_π ⊆ D'_n(0) ⊆ W_{2π}` for the
    rotation-invariant events `W_t` = {every range is shorter than `t`}.
  - **Proved: rotation reduction.** Averaging over rotations of the slit
    grid, Cauchy-Schwarz gives the one-arm credit for free:
    `d̄_n >= κ_n ū_n^2 n^{5/48-o(1)}`. So the rotated (ii) needs only
    `κ_n >= n^{-δ}` with `2ᾱ + δ < 7/24`, where `κ_n` compares
    antipodal slit directions with independent ones. A single wide
    component always anticorrelates the two sides.
  - **Numerically dead: the proxy `W_π`.** Its exponent is about 0.23,
    above 3/16, so the rotation-invariant radial proxy cannot give (ii).
    The event `D'_n(0) ⊆ W_{2π}` is almost all of `E0`.
  - **Numerics.** `κ_n` decays with `δ̄ ≈ 0.007`, and `2ᾱ + δ̄ ≈ 0.25`,
    against 7/24 ≈ 0.29.

  **Next:** prove `κ_n >= n^{-δ}` for small `δ`. This is an
  antipodal-versus-independent comparison of the rotated slit events,
  and a candidate proof is a per-scale coupling of the angular positions
  of wide components. Then transfer `d̄_n` back to the axis event
  `P(D'_n(0))`, for example by RSW quasi-invariance under rotation of the
  slit.

* **The rotation margin returns the one-arm credit (w22-123,
  2026-09-19).** See `fpbs-rotation-margin-returns-one-arm-credit`.

  - **Obstruction to (K).** Let `ρ` be the distance from the random slit
    angle to the bad set.
    - Proved: `P(L^Φ|U^Φ) <= κ_n <= π P(L^Φ|U^Φ)/E[ρ|U^Φ]`.
    - So, under the margin hypothesis `E[ρ|U^Φ] >= n^{-o(1)}`, (K) is
      equivalent to `ζ̄ + ᾱ < 7/24`. That is stronger than (ii) by
      `ᾱ - 5/48`: the Cauchy-Schwarz credit `n^{5/48}` is paid back in
      `κ_n`.
  - **Proved: the exact residual.** We have `κ_n = R_n/S_n`, where
    `R_n = d̄_n P(E0)/ū_n^2` and the slack is `S_n >= 1`.
    - The rotated (ii) is *equivalent* to `R_n >= n^{-δ}` for some
      `δ < 7/24 - 2ᾱ`.
  - **Proved: the Poisson independent-offset model.**
    - `R_n = 1` exactly, and the margin is of order one.
    - But `κ_n ≍ P(U^Φ|E0)`, so (K) with `δ -> 0` is false there.
  - **Numerical, `n <= 256`.** `R_n` stays within 1% of 1, and two wide
    components are rare (`P(N>=2|E0) <= 0.04`), so this is a one-hole regime.
  - **Next.** Prove the conditional decorrelation (R): approximate
    independence across scales of the angular offsets of wide white
    components given `E0`. Then prove the axis transfer (T).
