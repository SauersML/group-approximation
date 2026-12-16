---
rg: 2
id: linear-sofic-nonsofic-group
kind: claim
title: Exhibit a linear sofic group that is not sofic
root: true
distinct_from:
  hyperlinear-nonsofic-group: that separates hyperlinearity from soficity (Pestov 3.4); this separates complex linear soficity from soficity, and no implication between hyperlinear and linear sofic is known in either direction.
  weakly-sofic-not-sofic: that is the settled separation for weak soficity; this is the separation one step lower in the chain.
---

**ANSWERED, if a 2026 preprint is right (2026-12-15).** `EL_3(Z[N])` is linear sofic over `C` and not sofic, for an explicit sofic group `N`:
[[linear-sofic-nonsofic-in-every-characteristic]], through [[c-linear-sofic-rigid-defect-via-group-rings]]. The same works in every characteristic. It rests on Kun--Thom, arXiv:2608.06222, Theorem B, a preprint of 2026.
If Corollary D of Alekseev--Liu--Thom, arXiv:2609.37761v2, is right as well, the group is not even hyperlinear.
In positive characteristic there are finitely presented examples: [[fp-linear-sofic-nonsofic-group]].

The text below was written while this was open. Its remark that a witness needs non-algebraic rank models holds for localization pairs of commutative rings; the models of
`EL_3(Z[N])` are algebraic.

The problem: exhibit a countable group that is linear sofic over `C` but not sofic.

Arzhantseva--Paunescu, arXiv:1212.6780, after Proposition 4.5: "The following
result shows that linear soficity is a priori weaker than soficity. Observe
that the converse is open."  Question 8.5 asks: "Are all linear sofic groups
indeed sofic?"

Before August 2026 the question was out of reach, because no nonsofic group
was known.  Now the candidates are the known nonsofic groups:

- the Leavitt unit group of [[openai-leavitt-unit-nonsofic]];
- the Kun--Thom wreath of [[kun-thom-nonsofic-wreath]].

## Attempts

- **How it was settled, and what failed on the way (2026-12-15 and 16, ga-nonsofic).**
  - *What works.* Put the compression defect into a sofic group `N` without property (T), and get property (T) from `EL_3` over the group ring. The rank models come from `N`.
  - *An amenable `N`* would make everything simpler. It cannot come from the configuration used here, because `N` moves a half-tree onto two disjoint parts of itself. Residually finite groups have no perfect compression pair at all.
  - *Finite presentation of `N`.* An older page said that it fails because the vertex groups are not finitely presented. That lemma is false, and `N` is finitely presented: [[self-similar-wreath-amalgams-are-fp]].
  - *Finite presentation of the matrix group.* It breaks at `K_2` of the group ring. In characteristic `p` the uncontrolled part is `p`-primary torsion and can be killed; in characteristic 0 this is open.

- **Kun--Thom wreath.** [[sofic-linear-weakly-sofic-chain-has-a-strict-link]]
  says that deciding whether `W` is `C`-linear sofic settles which inclusion is
  strict.  The positive side is [[kun-thom-wreath-linear-sofic]].  Glebsky's
  permanence (residually finite quotient over a weakly sofic kernel) has no
  known rank-metric analogue, and his equation characterization does not
  retain the rank metric.
- **Leavitt unit group.** Not attempted here.  A characteristic-two Kaplansky
  failure would push it the other way; see [[non-linear-sofic-group]].
- **The complex-linear row of the defect criterion (2026-09-12, lane
  `weakly-sofic-extension`).**
  - A `C`-linear sofic group carrying a nontrivial rigid defect is nonsofic,
    which answers Question 8.5 ([[linear-sofic-nonsofic-via-c-rank-row-defect]],
    needing [[c-linear-sofic-group-carries-nontrivial-rigid-defect]]).
  - The opposite outcome, [[c-linear-sofic-groups-kill-rigid-compression-defects]],
    settles [[non-linear-sofic-group]] over `C` instead.
  - Algebraic models of localization pairs normalize, so a witness needs
    non-algebraic rank models.
  - Property (T) forces no rank rounding over `C`
    ([[kazhdan-rank-rounding-fails-over-every-field]]), so such models are not ruled
    out.
- **Rank-sofic lamp actions (2026-09-17, sw-068).**
  - For the Kun--Thom coset wreath over any field of characteristic other than two, a rank
    model of `W` is the same thing as a `G`-invariant measure on `2^(G/Gamma)` realized by
    commuting equivariant idempotents, with rank as the measure. This defines the class of
    rank-realized actions.
  - The rank radical of `W` equals `K_even` iff every rank-realized action of `G` has a
    `G`-invariant `Gamma`-fixed algebra, the rank row of Kun--Thom Theorem C. Otherwise an
    explicit lamp quotient `W/N_mu` is linear sofic and nonsofic
    ([[kt-wreath-rank-radical-is-rank-fixed-algebra-rigidity]]).
  - `W` is linear sofic iff the generalized Bernoulli action is rank-sofic: lamp measures are
    closed under averaging with `delta_0`, XOR convolution and weak-* limits.
  - Over `C` the witness is [[kt-pair-c-rank-sofic-action-moves-fixed-algebra]], routed to the
    defect node by [[c-rank-row-defect-via-rank-sofic-lamp-action]].
  - Sofic and profinite actions never witness, so a witness is a nonsofic, non-profinite
    rank-realized action.
