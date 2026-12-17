---
rg: 2
id: fpbs-normal-subgroup-bounded-cost-fixed-price-one
kind: claim
title: An infinite normal subgroup of infinite index with uniformly bounded action cost forces fixed price one
refuted_by:
  - usual-cost-rules-fail-together-with-fixed-price
  - openai-group-without-fixed-price-is-free-by-cyclic
distinct_from:
  fpbs-factor-invariance-equals-fixed-price: that is the general equivalence between fixed price and cost invariance under free factor maps for a fixed group; this is a specific sufficient structural condition, an infinite normal subgroup of infinite index whose free actions have bounded cost, asserted to give fixed price one.
  fpbs-burnside-upper-cost-one: that is the numerical assertion c_n=1 for large odd Burnside groups; this is a general statement about group extensions, which would imply that assertion through the route fpbs-burnside-upper-cost-one-via-normal-closure but is not implied by it.
artifacts:
  - research/artifacts/fpbs/docs/normal-subgroup-fixed-price.md
---

**REFUTED (2026-12-16)** by `usual-cost-rules-fail-together-with-fixed-price`, item 6: the kernel of a map of the rank-100 amalgam to `Z` has cost at most 100 in every free action, and the group does not have fixed price one. That kernel is not finitely generated. **Since 17 December 2026 also refuted for finitely generated `N`**, by `openai-group-without-fixed-price-is-free-by-cyclic`: another map of the same group to `Z` has a free kernel of rank 199. A preprint of D. Goel of 13 December 2026 (https://doi.org/10.5281/zenodo.25185506, Theorem A) states the same with hyperbolic groups `F_r ⋊ Z`; we have not checked its proof and do not need it here. *For the group of a closed surface as `N` the statement stays open, and with it the case of closed hyperbolic 3-manifolds.* The main input is the theorem of OpenAI, *A group without fixed price*, 5 October 2026, not refereed (`fpbs-rank-100-amalgam-has-no-fixed-price`). The text below was written while this was open.

**Statement (false).** Let `N` be an infinite normal subgroup of a countable group `Gamma`
with `Gamma/N` infinite. Suppose there is `K < infinity` such that every
essentially free p.m.p. action of `N`, ergodic or not, has cost at most `K`.
Then every essentially free p.m.p. action of `Gamma` has cost one, i.e.
`Gamma` has fixed price one.

This is the fixed price version of Gaboriau's normal subgroup theorem, which
gives only infimal cost one (Donoso-Echenique--Silva, arXiv:2608.20472,
Theorem 2.2). The hypothesis holds with `K = d(N)` for finitely generated
`N`, and with `K = 2` for every infinite subgroup of a large odd free Burnside
group by `fpbs-burnside-common-upper-cost`.

**Known cases.** Direct products of two infinite countable groups have fixed
price one with no cost hypothesis (Khezeli, arXiv:2509.08325, Theorem 1.1).
Bevilacqua--Bowen, arXiv:2510.05459, state that `Gamma x Gamma` was previously
known only when `Gamma` has an infinite amenable subgroup, so the statement is
not classical even for finitely generated `N` with a commuting complement.
Infinite amenable `N` is covered by Gaboriau's weakly normal criterion.
`fpbs-quotient-split-actions-have-cost-one` proves the conclusion for every
action that factors onto a free finite-cost action of `Gamma/N`.

**Consequence.** With `fpbs-burnside-normal-closure-split` and
`fpbs-burnside-common-upper-cost` this gives `c_n = 1`, i.e.
`fpbs-burnside-upper-cost-one`, through
`fpbs-burnside-upper-cost-one-via-normal-closure`. That would close the
Burnside counterexample branch `fpbs-burnside-positive-upper-cost` in the
negative direction.

## Attempts

* **Theorem A plus weak containment.** Section 1 of the linked note proves
  cost one for quotient-split actions: select a sparse set of whole `N`-orbits
  as the preimage of a small complete section of the quotient action, use the
  bounded `N`-cost only there, attach every other point by one edge, and
  connect the selected orbits through a fibrewise-sparse complete section.
  The natural upgrade exhibits such an action weakly contained in the
  Bernoulli shift, so that monotonicity of cost under weak containment and
  Abert--Weiss maximality give fixed price one. **Dead for nonamenable `N`:**
  `fpbs-quotient-split-not-bernoulli-contained` shows no action with a
  nontrivial `N`-invariant factor is weakly contained in the Bernoulli shift.
  That kills `fpbs-dead-split-cost-one-weak-containment-transfer`.
* **Select `N`-orbits inside an arbitrary action.** Theorem A needs an
  `N`-invariant set of small positive measure meeting every orbit. **Where it
  dies:** no such set exists when the restriction to `N` is ergodic, which is
  already the case for the Bernoulli shift of `Gamma`. This is the
  vertical-constancy obstacle that Khezeli's proof for products avoids with
  horoball processes built as weak limits of factors of i.i.d.
* **Adapt Khezeli's horoballs to extensions.** Khezeli's weak limits of
  factors of i.i.d. live on the weighted product metric `d + d'/c` of
  `G x G'`, whose horoballs have infinite sections in both coordinates.
  **Where the literal transfer dies:**
  `fpbs-split-product-metric-needs-finite-conjugacy-orbits` shows the same
  formula on `N semidirect H` is left-invariant and proper only when every
  `H`-conjugacy orbit in `N` is finite. That fails for the Burnside split of
  `fpbs-burnside-normal-closure-split`. An adaptation needs a non-product
  left-invariant metric whose horoballs still have infinite `N`- and
  `H`-sections, and none is constructed.
* **Restate as factor invariance.** Under the hypothesis, the statement is
  equivalent, through `fpbs-factor-invariance-equals-fixed-price` and Theorem
  A, to cost preservation along `alpha x sigma -> alpha` for free actions
  `alpha` of `Gamma` and free finite-cost actions `sigma` of `Gamma/N`. This
  is a restatement, not a reduction, so it is not recorded as a route.
* **Derive it from a known fixed-price-one criterion.** Section 6 of the
  linked note checks each verified criterion against its source. Gaboriau's
  normal and commensurated criteria bound the cost of `Gamma` by the cost of
  `N`, so they need cost one on `N`, while the hypothesis gives only `K`. The
  chain criteria and Slutsky's Corollary 1.2 need an amenable or
  fixed-price-one starting subgroup. The others need products, commuting
  subgroups or higher rank, apart from two direct criteria: Slutsky's
  Theorem 1.1, and Bevilacqua--Bowen Theorem 8.1 (a limit-amenable, partially
  doubly recurrent action of normalized cost one). Under the hypothesis,
  Gaboriau's Theorem 2.56 already gives infimal cost one, so the claim is
  exactly the fixed price question for these extensions. **Where it waits:**
  for `pi_1(M)`, the case this claim is meant for, only the two direct
  criteria remain.
  - Balls fail Slutsky's test (Remark H), and so do sets inside cyclic
    subgroups.
  - The horosphere, geodesic and horofunction actions are not partially
    doubly recurrent (Proposition F).
  - The overlapping neighbourhoods property behind Corollary 9.4 fails for
    word metrics (Proposition G).
  Other sets for Slutsky's criterion and other amenable actions for Theorem
  8.1 are untested.
