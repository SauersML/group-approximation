---
rg: 2
id: op-finite-extension-sofic-iff-section-action-sofic
kind: claim
title: For a nontrivial finite normal subgroup N of a countably infinite group W, W is sofic exactly when the twisted section action of W/N is a sofic action, and exactly when some free action of W/N that lifts to W is sofic
distinct_from:
  weakly-bernoulli-liftable-action-makes-extension-sofic: that proves one direction for finite central kernels over a finitely presented sofic base, from a lift weakly contained in Bernoulli; this is an equivalence for every nontrivial finite normal kernel, with no presentation hypothesis, tested on one explicit action.
  rokhlin-finite-kernel-ascent-iff-liftable-entropy-unbounded: that characterizes Rokhlin maximality of W by the entropy of the section action joined with Bernoulli shifts; this characterizes soficity of W by soficity of the section action.
  finite-commuting-extension-of-a-sofic-action-is-sofic: that adjoins a commuting finite group to a sofic set action; here the kernel need not split off, and the statement is about the group W.
---

## Setting

`W` is a countably infinite group, `N ◁ W` is finite with `n = |N| >= 2`, `Q = W/N`, and `π : W -> Q` is the quotient map.

- **Sofic action.** A free p.m.p. action `Q ↷ (Y, ν)` is *sofic* if for every finite `F ⊆ Q` containing `1`, every
  finite Borel partition `P : Y -> C` and every `ε > 0` there are a finite set `V`, bijections `σ(q)` of `V` for
  `q ∈ Q` with `σ(1) = id`, and a map `p : V -> C`, such that for a proportion at least `1 - ε` of the `v ∈ V`
  - `σ(q)σ(q')v = σ(qq')v` for `q, q' ∈ F`, and `σ(q)v ≠ v` for `q ∈ F \ {1}`;

  and the law of `(p(σ(q)v))_(q ∈ F)` for uniform `v` is within `ε` in total variation of the law of
  `(P(qy))_(q ∈ F)`.
- **Lifts.** For a p.m.p. `W`-action `X`, the space `X/N` of `N`-orbits carries the image measure and the `Q`-action
  `π(w)Nx = Nwx`. A free p.m.p. `Q`-action `Y` *lifts* if `Y ≅ X/N` for some free p.m.p. `W`-action `X`.
- **Weak containment.** `Y` is weakly contained in `Z` if for all finite `F ⊆ Q`, finite partitions `P` of `Y` and
  `ε > 0`, some partition `P'` of `Z` has the law of `(P'(qz))_(q ∈ F)` within `ε` of that of `(P(qy))_(q ∈ F)`.
- **The section action.** `Ω` is the space of maps `s : Q -> W` with `π s = id`, where the `s(q)` are independent and
  uniform in the cosets `π^(-1)(q)`, with `W`-action `(w.s)(π(w)q) = w s(q)`. Then `Ω/N` is a `Q`-action.

## Statement

1. `Ω/N` is a free `Q`-action that lifts, and the following are equivalent.
   - (a) `W` is sofic.
   - (b) `Ω/N` is a sofic action of `Q`.
   - (c) Some free p.m.p. action of `Q` that lifts is sofic.
2. Suppose `Q` is sofic, and some free p.m.p. `Q`-action that lifts is weakly contained in a Bernoulli shift of `Q`
   (for example, it is weakly contained in every free action, or it is a Bernoulli shift with a base that is not one
   point). Then `W` is sofic.

## What it means

- **Two sufficient conditions for Rokhlin ascent recorded in this graph stay inside the sofic world.** Over a sofic quotient, cases (i) and
  (ii) of `finite-kernel-rokhlin-ascent-from-weakly-minimal-lift` apply only when `W` is already sofic, by item 2. So
  they can never give maximal Rokhlin entropy over a nonsofic finite extension of a sofic group. This says
  nothing about case (iii), the direct-product equality for the section action, or about the general inequality with a
  constant `c` in that claim.
- **Where nonsoficity would show.** If `Q` is sofic and `W` is not, then `Ω/N` is an explicit free nonsofic action of `Q`.
  For Deligne's triple cover `1 -> C_3 -> E_3 -> Sp_4(Z) -> 1`, soficity of `E_3` is equivalent to soficity of one explicit action of `Sp_4(Z)`.

## Open questions it bears on

By itself it settles none of these. In each case it turns a question about `W` into one about a single action of `W/N`.

- **Finite-by-sofic groups.** There is a nonsofic group with a nontrivial finite normal subgroup and a sofic quotient
  exactly when, for some such pair, the section action of the sofic quotient is not sofic. If that group is finitely
  generated, it answers Timar's Question 2 with no, by `unlabelled-cayley-soficity-gives-finite-by-sofic`. Such groups exist
  if Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), is right: see
  `soficity-not-visible-in-unlabelled-cayley-graphs`. The resulting nonsofic action is
  `op-sp2g-z-section-action-free-mixing-nonsofic`.
- **Deligne's triple cover.** `deligne-triple-cover-is-sofic` holds exactly when the section action of `Sp_4(Z)` for
  `C_3 ◁ E_3` is sofic. Both sides are open.
- **`SL_3(Z)`.** If some extension of `SL_3(Z)` with nontrivial finite kernel is not sofic, then its section action proves
  `sl3z-admits-nonsofic-action`; for Păunescu's sense of soficity, used there, see the comparison in
  `op-sp2g-z-section-action-free-mixing-nonsofic-proof`. No such extension is known here. The converse is not claimed: a nonsofic action of
  `SL_3(Z)` need not come from a nonsofic extension.

## Prior work

- The central, finitely presented case of (c) ⇒ (a), for a lift weakly contained in Bernoulli, is
  `weakly-bernoulli-liftable-action-makes-extension-sofic`. Its artifact
  `research/artifacts/weakly-bernoulli-lifts-sofic-transfer-and-sp4-2026-09-13.md`, Section 8, records that Gohla and
  Thom (arXiv:2403.09582, Remark 3.5) have a mechanism in the converse direction for limit actions. Not re-read here.
- The section action and its freeness are from
  `research/artifacts/rokhlin-finite-kernel-ascent-equivalence-2026-09-13.md`, Section 1.
- For `N = {1}` the space `Ω` is one point, so the hypothesis `n >= 2` is needed. Lemma 1.1(2) of that artifact omits it.
- No priority is claimed. The literature was searched on 2026-12-15 by two web queries on Rokhlin entropy and finite
  extensions, not by a dedicated search for this equivalence.
