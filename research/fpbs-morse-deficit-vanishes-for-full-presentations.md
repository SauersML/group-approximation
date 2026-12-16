---
rg: 2
id: fpbs-morse-deficit-vanishes-for-full-presentations
kind: claim
title: Well-founded Morse matchings over short trivial words almost exhaust the cycle dimension of every Bernoulli Cayley graphing
refuted_by:
  - usual-cost-rules-fail-together-with-fixed-price
artifacts:
  - research/artifacts/fpbs/docs/bernoulli-morse-collapse-criterion.md
  - research/artifacts/fpbs/docs/dual-forest-morse-matching-one-relator.md
  - research/artifacts/fpbs-relative-cayley-cost-letter-saturation-2026-09-18.md
distinct_from:
  fpbs-bernoulli-cycle-tail-compactness: that asks for compact near-minimizing sequences among arbitrary graphings; this restricts to subgraphings of one Cayley graphing organised by cell matchings, so it additionally contains subgraphing attainment (Q3 of the artifact) and can fail even if the cost-Betti equality holds
  fpbs-bernoulli-morse-collapse-criterion: that proves the criterion and the limit formula; this is the open assertion that the limit is zero
---

**REFUTED (2026-12-16)** by `usual-cost-rules-fail-together-with-fixed-price`, item 4: for the rank-100 amalgam the Bernoulli shift has cost above `1 + beta_1^(2)`, so the deficits stay above a positive number. The instances below where the limit is 0 are not touched. The main input is the theorem of OpenAI, *A group without fixed price*, 5 October 2026, not refereed (`fpbs-rank-100-amalgam-has-no-fixed-price`). The text below was written while this was open.

**Statement (false).** For every infinite group `Gamma` with a finite generating set `S`,

```text
lim_{L -> infinity} m(P_L) = 0.
```

Here `m(P_L)` is the Morse deficit of the list of all words of length at most `L` that are trivial in `Gamma`, as
defined in `fpbs-bernoulli-morse-collapse-criterion`.

By Theorem B there, this is equivalent to `C_sub(S) = 1 + beta_1^(2)(Gamma)`: the Bernoulli cost excess over the
Betti number is approached by generating Borel subgraphings of the Cayley graphing `Phi_S`.

**Stronger forms.**

- Deficit zero for one finite presentation. This is (Q1) of the artifact, and follows from this claim together with
  depth compactness (Q2).

**Instances that hold.**

- `Z^2`, and products of groups whose factors have generators of infinite order.

**Instances that are open and fixed-price-relevant.**

- Infinite one-relator groups. Here the target mass is exactly the proper-power ceiling `1/m`.
- Infinite Kazhdan groups.

A counterexample would need a group whose Bernoulli cost excess is not reached inside a Cayley graphing, or one where
the cost–Betti equality fails.

## Attempts

**Route a near-optimal graphing through the Cayley graphing (Q3).** Take a near-minimizing graphing `Psi`, write each
`Psi`-edge as a Cayley path of length `l`, and keep only the Cayley edges used. The attempt dies at the cost count:
the union of the paths can cost up to `l` times `c(Psi)`, and nothing forces the paths to share edges.

**Commuting-direction chains, as in the product calibration.** Each removed `s`-edge is recovered along the orbit of
a generator `c` of infinite order, through a commutator relator `[s, c]`. This needs every generator to commute with
an element of infinite order, independent of the generator itself. The attempt dies for torsion-free hyperbolic groups,
including hyperbolic one-relator groups and hyperbolic Kazhdan groups. There centralizers are cyclic, so a commutator
`[s, c]` with `c` of infinite order forces `c` to be a power of the root of `s`. The `c`-orbit chain then runs along
the `s`-line itself, and the recovered edge reappears among its own descendants.

**2026-09-17 (swarm-0917-w5-fp-cycle-tail): prove the limit through one finite list (Q1 or Q2).** This dies at an l2
mass bound. `fpbs-morse-mass-bounded-by-relator-boundary-rank` proves `mu(M) <= rho(R) = dim cl im d2^R` for every
finite list, so `m(R) = gap(R) + A(R)` with the relation gap `gap(R) = z - rho(R)`. The gap is not always zero:
`fpbs-lamplighter-fixed-list-morse-attainment-fails` shows `gap(R) >= 2^-(K(R)+1)` for every finite list on
`Z/2 wr Z`, while this claim holds there (`C_sub = 1`). So no fixed finite list can witness the limit in general. What
survives: `gap(P_L) -> 0`, so this claim is equivalent to `lim_L A(P_L) = 0`, asymptotic attainment of the l2 rank by
well-founded matchings. For finite presentations `gap = 0`, and there (Q1) is exactly `A(R) = 0`. Artifact:
`research/artifacts/fpbs/docs/morse-l2-inequality-and-lamplighter-gap.md`.

**2026-09-17 (swarm-0917-w5-pull-fp-1): dual-forest matchings along a two-incidence edge class.** This proves (Q1),
and hence this claim, fixed price and `C(b) = 1 + beta_1`, for every infinite `<S | w^m>` in which some generator is
used exactly twice in `w`. See `fpbs-one-relator-twice-used-letter-fixed-price`.

- By Weinbaum the boundary cycles are embedded, so each `s`-edge lies on exactly two distinct cycles.
- The dual graph on cycles has component `<w,t><w>`. The Freiheitssatz gives an element of infinite order in
  `<w,t>`, so the components are infinite.
- Matching each cycle to the `s`-edge toward its parent in a BFS forest around sparse iid markers gives mass
  `(1 - eps)/m`. Mass transport makes the trees finite, and children of a matched edge are exactly its tree children.
- This reaches the proper-power ceiling `1/m` with the single relator `w^m`.

It does not reach the general claim, and dies as a general method at the incidence count. If every letter is used at
least three times, an `s`-edge has `k >= 3` incidences. A matched edge is then a child of the matched edges of all
`k - 1` other incident cells, so well-foundedness needs a Borel peeling of the incidence hypergraph, which nothing
here supplies. Kazhdan groups, and one-relator groups in which every letter repeats, are untouched. Artifact:
`research/artifacts/fpbs/docs/dual-forest-morse-matching-one-relator.md`.

**2026-09-17 (swarm-0917-w5-pull-fp-3, transplanter, group-rings): split the premise, and fix the Q3 route by
letting S grow.** The Q3 attempt above dies because it keeps the long edges as Cayley paths. Keep them as generators
instead:

- Split each piece of a near-optimal `Psi` into translations `x -> gamma.x`.
- Truncate to finitely many labels `F`.
- Back up the `S_0`-edges that are not yet connected. They have vanishing measure by dominated convergence.

This gives `C(a) = lim_R C_sub^a(B_R) = inf_S C_sub^a(S)` for every free action. So
`lim_R lim_L m_(B_R)(P_L) = C(b) - 1 - beta_1`, and at a fixed `S` this claim is exactly
`C(b) = 1 + beta_1` plus `(Q3)(S)`, where `(Q3)(S)` is upward closed in `S`.

Consequences:

- The Morse form of the cost–Betti target is lossless once `S` may grow.
- The only surplus of this claim over the target is attainment at small `S`, which no route to tail compactness needs.
- A failure at one `S` does not refute the target.

Group-rings transplant: `rho` is the von Neumann rank of `d2` over `Z Gamma`, so it does not depend on the action. All
action dependence sits in `A`. Ring tools produce division-closure pivots, not `±1` acyclic Morse pivots, since
`[[1,1],[1,-1]]` has rank 2 and no admissible pivot pair. So they stop at `A`.

Still open here: `(Q3)(S)` at small `S` for nonamenable, non-treeable groups. Test cases are `<S | w^m>` and
2-generator Kazhdan groups. Claim `fpbs-cost-is-limit-of-cayley-subgraphing-costs`; artifact
`research/artifacts/fpbs/docs/adapted-generating-sets-make-morse-deficit-lossless.md`.

### 2026-09-17 (swarm-0917-w5-fp-morse, inverter, reframing): fixed-S price split; claim stays OPEN

**Result.** New ESTABLISHED claim `fpbs-hole-at-s-is-s-price-plus-invariant-cayley-cost`.

- **(H1)** `C_sub^a(S)` is antitone under weak containment at a fixed `S`. Approximate by conjugates and back up the
  generator edges that are not connected.
- **(H2)** `c_inv(S) = C_sub^(a_inf)(S)`.
- **(H3)** The hole at `S` holds iff `C_sub^b(S) = 1 + beta_1`, iff (P1) and (P2) hold:
  - (P1) `S`-fixed price;
  - (P2) the invariant Cayley cost is `1 + beta_1`.
- **(H4)** (P2) holds for Kazhdan and for amenable groups. So for Kazhdan groups the hole at `S` is exactly `S`-fixed
  price.

**Literature.** `fpbs-invariant-cayley-cost-literature-status` imports two sources.
- The hole at one `S` implies that the invariant cost of `Cay(Gamma, S)` equals `cost(Gamma)`. Beringer–Pete–Timár
  (arXiv:1609.07043) record that statement as unknown in general. This updates "We know no reference either way" in
  the collapse-criterion artifact.
- Hutchcroft–Pete give the invariant half at every `S` for Kazhdan groups, and they say their method cannot reach
  `cost*`.

**Biography of a counterexample.** A failure at `(Gamma, S)` is visible only at the factor-of-iid end: every free
action is at least as good at `S`. It comes through one of two channels:
- (P2) fails, which gives a Beringer–Pete–Timár counterexample;
- (P1) fails, meaning cost is attained invariantly inside `Cay(Gamma, S)` but not as a factor of iid.

**Dead ends recorded** in `research/artifacts/fpbs-fixed-s-price-split-2026-09-17.md`, Section 5:
1. **Percolation-cluster certificates.**
   - Unique cluster plus arrows gives `C_sub^b(S) <= 1 + theta_S(p)(d/2 - 1)`.
   - Not necessary: for `F_2` at `{a, b, ab}`, `p_u = 1` and the certificate gives 3, but the hole holds via the
     basis treeing.
   - For `beta_1 = 0` it needs `p_c = p_u` at `S`.
2. **Hyperfinite coarsening.** Relative cost over hyperfinite `H` fails because `S`-edges cross `H`-classes with density
   bounded below by the spectral gap (sketch). This is the same obstruction as Voronoi-cell contraction and as sliding
   bridges to crossing edges, where simultaneous replacements interfere.
3. **Stepwise Hutchcroft–Pete transfer.** Already dead by `fpbs-hp-condensation-bernoulli-exit` (A)–(B).
4. **FUSF of the Cayley graph.** On nonamenable groups with `beta_1 = 0`, FUSF = WUSF has infinitely many trees.

**Next falsifiable step.** Decide (P1) at a 2-generator Kazhdan `Cay(Gamma, S)`. A sufficient input would be this: does the
Hutchcroft–Pete invariant sparse subgraph, joined with iid, lie in the weak closure of factor-of-iid subgraphings of
`Cay(Gamma, S)`?

**2026-09-18 (swarm-0917-w6-w6-fp-pull, transplanter, operator-algebras): move Poulin–Wróbel's cutting
(arXiv:2606.23506, Theorem 3.4) to Bernoulli by replacing its `Z/n` phase windows with a Borel rule.** The attempt
dies for the whole fixed-position class whenever `Lambda = <P>` is nonamenable. New ESTABLISHED claim:
`fpbs-fixed-position-morse-matchings-die-on-bernoulli`.

1. **Heights force invariance.** Take a well-founded matching of each cell to its `s`-edge at one designated
   position. Its height sublevel sets `X_k` grow by at most `delta = mu(X \ A)` per level and are `2 delta`-almost
   invariant under every `p in P`.
2. **Bernoulli has a gap.** On Bernoulli, `L^2_0` restricted to `Lambda` is a sum of `l^2(Lambda / K)` with `K`
   finite. So the Kesten gap applies, and it gives `delta >= min(1/4, 3(1 - rho)/32)`.
3. **What it means.** Lemma 3.3's phases are not a removable artifact of the proof. Any cutting at a fixed position
   must build a structure that is almost invariant under `Lambda`.

**Survivors:**
- matchings whose position varies from cell to cell (dual-forest type);
- for `m >= 2`, schemes where the transversal is modulated;
- longer trivial words.

**Calibration:**
- `<P>` cyclic (twice-used letter, `m = 1`): no obstruction.
- PW's coset action: no gap, so no obstruction.
- The class already fails at a presentation of `F_3`.

Artifact: `research/artifacts/fpbs/docs/fixed-position-cutting-spectral-obstruction.md`.

**2026-09-18 (swarm-0917-w7-w7-fp-pull, transplanter, logic-computability): read Morse height as a coarse modulus
and ask whether bounded-height certificates can reach the ceiling.** This dies, for every nonamenable group, at the
routing tail inequality.

- *Dictionary.* A removed edge of recovery height `H` over relators of length at most `k` has its endpoints joined in
  `Phi'` by a path of length at most `(k-1)^H`. So a bounded-height matching retains a coarsely equivalent subgraphing,
  which is the Morse form of the CGdlS coarse modulus.
- *Where it dies.* `fpbs-quantitative-routing-tail-bound` then gives
  `2 nu(E_M^{>H}) >= h - d (|S| - 1 - mu(M)) |B_G((k-1)^H)|` on every free action.
- *Consequences when `beta_1 = 0`, which includes Kazhdan groups:*
  - bounded-height matchings have deficit at least `h / (d |B_G((k-1)^H)|)`;
  - near-optimal families over a fixed list keep mass `h/2` above every fixed height;
  - depth-one witnesses over `P_L` need `L >= log_d(h / (d eta))`.
- *What is ruled out.* Finite certificates of fixed `(k, H)` cannot succeed, and any proof of this node must build
  matchings with non-tight heights.
- *What is not ruled out.* This is not an obstruction to the node itself. `F_2 x Z` meets the inequality through
  geometric-stopping heights.
- *Status.* The node stays OPEN.

Claim: `fpbs-near-optimal-morse-matchings-have-non-tight-heights` (ESTABLISHED, written deduction).

### 2026-09-18 — swarm-0917-w8-w8-fp-pull (transplanter, stability-approximation): single-letter variable-position matchings die on Bernoulli

- *Approach.* Extend the dual-forest matching of `fpbs-one-relator-twice-used-letter-fixed-price` to a letter `s`
  used `k >= 3` times, by any Borel peeling of the incidence hypergraph (a variable position in each cell).
- *Result (negative, ESTABLISHED).* `fpbs-single-letter-morse-matchings-die-on-bernoulli`. Every such matching on
  Bernoulli has deficit `>= (k - 1)(1 - rho)/(6 k^2)`, where `rho` is the Kesten radius of the transport group
  `Lambda_s = <h_a h_b^{-1}>`.
- *Where it dies.* (M3). Height sublevels are `2k delta`-almost `Lambda_s`-invariant, the gap forces one thick level,
  and the top property bounds that level's mass by the unmatched mass.
- *Changes belief.* `abaBabcdcDcd` has all four `Lambda_s` nonamenable, yet the group (`F_2 *_Z F_2`) has fixed price.
  So one-relator single-letter routes are closed even where the node holds.
- *Not ruled out.*
  - Multi-letter matchings.
  - `m >= 2` cell types.
  - Growing word lists `P_L`. This is where the node lives.
- *Status.* The node stays OPEN.

### 2026-09-18 — swarm-0917-w9-w9-fp-pull (transplanter, calibration): letter-share cap for all matchings, and a barrier for balanced ones

- *Approach.* Run the w8 height-sublevel and Kesten argument on arbitrary matchings over arbitrary lists. Heights
  are global across letters, and the argument is taken one pair (cell type `r`, letter `s`) at a time.
- *Result (negative, ESTABLISHED).* `fpbs-letter-saturated-morse-matchings-die-on-bernoulli`, Theorem A. On
  Bernoulli, every Morse matching has letter share `mu(r -> s) <= 1 - (k_rs - 1)(1 - rho_rs)/(6 k_rs^2)`. This holds
  whatever the other letters, other types and positions do. The w8 theorem is the case `m = 1` with one letter.
- *Barrier (ESTABLISHED, about the method).* Proposition D. For balanced shares, the full per-letter inequality
  system is satisfied at zero deficit by a lockstep profile `u_j^s = lambda^j/|T|`. The system consists of sublevel
  almost-invariance plus the gap, the thick-level count, and the Cheeger height tail. The profile works for every
  `lambda >= (k - 1)/(k - 1 + k|T|)` (sharp), and with `lambda -> 1`.
- *Where it dies.* Lemma 1'. The straddling mass of letter `s` at level `j` is bounded only by `delta` plus the
  other letters' removed mass above `j`, which is the same size as what it must control.
- *Changes belief.*
  - Over `P_L` the cap is vacuous. The per-type share needed is `z/m_L -> 0`, and even letter-pure matchings escape
    once `m_L > z/(1 - max c)`. So no per-(type, letter) spectral bound can refute this node.
  - At a fixed list, the remaining regime is: unsaturated (Theorem A), height-non-tight
    (`fpbs-near-optimal-morse-matchings-have-non-tight-heights`), and jointly balanced across letters beyond what
    `Sigma` sees. The sharp test is `m({abaBabcdcDcd}) = 0?`
- *Not ruled out.* Balanced multi-letter matchings at any list. An attack on them needs the joint law of per-cell
  height vectors, not per-letter marginals.
- *Status.* The node stays OPEN.

### 2026-09-18 — swarm-0917-w10-w10-fp-pull (transplanter, calibration): the sharp test, one side kept, is a relative problem in F_2

- *Artifact.* `research/artifacts/fpbs-amalgam-sharp-test-one-side-kept-2026-09-18.md`.
- *Reduction (written deduction, Prop 1).* On `abaBabcdcDcd`, keep every `a`- and `b`-edge. Then `Phi_{a,b} ∪ F`
  generates iff `F ∪ R_<v>` generates the restricted `F(c,d)`-Bernoulli relation, where `v = cdcDcd`. The proof is
  normal-form induction on alternations. So this family reaches cost 3 iff `RC(v) = 1`. `RC(v)` is the relative
  Cayley cost of `F(c,d)` over `<v>`, and `RC(v) >= 1`.
- *Class kill (Prop 2).* Certificates of the form "one letter's edges plus sparse edges" need `<s, v>` of finite
  index. By the Schreier rank formula that means `{s, v}` is a basis. `v` is Whitehead-minimal at cyclic length 5,
  so it is not primitive (`experiments/fpbs-amalgam-sharp-test-2026-09-17/whitehead.py`), and the same holds for `u`.
  The Morse form of this family is the `k = 3` single-letter matching, which w8 already killed.
- *Where it dies.* The step "sparse edges join `<s,v>`-cosets" fails, because `<s,v>` has infinite index for both
  letters on both sides.
- *Pivot rejected.* The ascending-HNN overgroup `M` of `Gamma_mal` is `<b,t | [t, b^-1 t b t^-1 b^2]>`.
  - Lemma B gives nothing about finiteness.
  - The converse transfer needs an action-wise form of the OPEN
    `fpbs-bounded-cost-outer-cyclic-extension-price-one`, which is circular for `Gamma_mal` (artifact §3).
- *Not ruled out.* Matchings inside `F(c,d)` relative to `<v>` that vary position and use both letters. The cross-letter
  need now lives in the rank-2 free group, with no `a` or `b`.
### 2026-09-18 — swarm-0917-w11-w11-fp-pull (obstruction-miner, host-geometry): layered twice-used-letter matchings die on cyclic-CSA groups

- *Approach.* Iterate the positive mechanism, the twice-used dual forest, along a letter order (Magnus/Tietze
  layering). Each matched `s`-cell uses `s` exactly twice, and otherwise uses only unmatched letters or later active
  letters. This covers commuting chains and every such scheme over any `S` and any `P_L`.
- *Result (negative, ESTABLISHED).* `fpbs-layered-twice-used-matchings-die-on-cyclic-csa`. On any non-cyclic
  torsion-free group whose maximal abelian subgroups are cyclic and malnormal, every such matching has
  `mu(M) <= |S| - 2`, on every free p.m.p. action. So the deficit is `>= 1 - beta_1`.
- *Where it dies.* The bottom layer.
  - Mass above `|S| - 2` forces at most one unmatched letter `t`.
  - (M1) turns each layer's two-occurrence relation into a nontrivial commensuration or square root of the
    previous subgroup.
  - Malnormality and CSA then lock every layer into `C(t)`, so `Gamma` would be cyclic.
- *Changes belief.* The node's only positive mechanism cannot reach zero deficit on any torsion-free hyperbolic
  group with `beta_1 = 0`. This includes closed hyperbolic 3-manifold groups, where fixed price `1` is known (Agol
  and Gaboriau), and torsion-free `Sp(n,1)` lattices. There, a proof of this node must use, on positive measure,
  either
  - letters used `>= 3` times (spectrally capped by w8/w9); or
  - a cyclic letter dependency (the balanced regime of w9 Proposition D).
- *Also checked, not written.*
  - Q3 (`C_sub = C`) for treeable actions, via a measured exchange lemma: swaps with pairwise edge-disjoint
    fundamental cycles keep a treeing a treeing. This is low impact.
  - Voronoi coarsening of a near-optimal graphing. This hits isoperimetry: a constant fraction of edges cross cells.
### 2026-09-18 — swarm-0917-w11-w11-fp-follow (follow-through, symbolic-dynamics): relative Cayley cost of the amalgamated line

- *Approach.* Bypass Morse matchings and attack `C_sub(S)` directly for `G = F_n *_{u=v} F(c,d)`. The `A`-side
  letters generate `R_A`, which contains the `v`-lines. So `C_sub(S) <= n + RC(v)`, where `RC(v)` is the cheapest
  subgraphing of `Phi_c cup Phi_d` that generates the `F(c,d)`-orbits once the `v`-lines are free. This is the w10
  need: decide `RC(cdcDcd) = 1`.
- *Result (positive, ESTABLISHED).* `fpbs-letter-contact-words-have-relative-cayley-cost-one`.
  - Suppose `H_s = <s, v>` meets `t^{-1} H_s t` nontrivially. Then `Phi_s` plus the `t`-edges out of a small complete
    section of the contact subgroup generate, so `RC(v) = 1` on **every** free action.
  - Hence `C_sub^a(S) = C(a) = n + 1 = 1 + beta_1` for every free action of these `G`. So this node's `C_sub` form
    holds for them. The Morse form follows via Theorem B of the collapse criterion, which is PROPOSED ESTABLISHED.
  - This covers relators with every letter used at least 3 times, for example `abaBab = cccddd` or `cdcdcD`. That is
    outside the twice-used-letter node, and outside every Morse class killed in w6–w9. The census finds 55 such
    contact classes of length at most 9.
- *Result (coupling, ESTABLISHED).* `fpbs-saturated-cayley-repair-couples-to-ascending-union`.
  - Sandwich: `max(1, rho_d(H_c) + rho_c(H_d)) <= RC(v) <= 1 + min rho`, where `rho_t(H)` is the one-letter repair
    cost.
  - `rho_t(H)` is relative cost with labels in `H t^{±1} H`.
  - `rho_d(<c, v>) = 0` on Bernoulli forces cost 2 for the Bernoulli shift of the ascending union
    `Gamma_v = lim(c -> c, d -> v)`.
  - For `v = ccdcDD` that union is the `Gamma_mal` chain. So the `c`-saturated route to `RC(ccdcDD) = 1` would refute
    `fpbs-mal-bernoulli-single-stage-floor`.
- *Where it dies (class kill).* Letter-saturated contact repair.
  - *Invariant.* `rank(H_s cap t^{-1} H_s t)`.
  - *Step.* The small complete section of `E_{a|I}`. At `I = 1` it is the whole space, and adjacent classes share
    exactly one `t`-edge.
  - *Words killed.* The sharp test `cdcDcd`, where both `H_c` and `H_d` are malnormal, and 1484 of the 1539 classes of
    length at most 9 in which every letter is used at least 3 times.
  - *What is left.* Cycle deletion across malnormal pairs, where packings are floored.
- *Changes belief.*
  - `abaBab = cdcDcd` is hard at the `A`/`B`-split level, not only at the Morse level.
  - Each saturated half of the split route is at least as hard as Bernoulli finite cost for a malnormally exhausted
    locally free group.
- *Not ruled out.*
  - Mixed families, whose `c`-edges create cycles in the `d`-class graph and conversely. The lower bound
    `rho_d + rho_c` may lie below 1.
  - Generating subgraphings of `Phi_S` that do not split along `A` and `B`.
- *Next step.* Decide whether `rho_d(H_c) + rho_c(H_d) > 1` for `cdcDcd` on Bernoulli. If it is, the split route dies.
- *Artifact.* `research/artifacts/fpbs-relative-cayley-cost-letter-saturation-2026-09-18.md`. Scripts are in
  `experiments/fpbs-relative-cayley-cost-2026-09-17/`.
- *Status.* The node stays OPEN.
