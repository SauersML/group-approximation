---
rg: 2
id: wreath-products-of-hyperlinear-are-hyperlinear
kind: claim
artifacts:
  - research/artifacts/wreath-theorem-adversarial-review-2026-12-15.md
title: The wreath product of two hyperlinear groups is hyperlinear, also over any set on which the acting group has amenable stabilizers
distinct_from:
  regular-wreath-over-sofic-group-permanence: "That needs a sofic acting group (Hayes--Sale); here the acting group is only hyperlinear."
  wreath-over-central-quotient-is-hyperlinear: "That is the case of an acting group that is a central quotient of a sofic group, by a different proof; this contains it."
  gkp-connes-embeddable-generalized-wreath-permanence: "That needs the action on the index set to be sofic and allows any stabilizers; this needs no soficity and asks for amenable stabilizers."
  binary-free-and-ordinary-coset-wreaths-share-hyperlinearity: "That is about lamps of order two, for any stabilizer with a hyperlinear amalgam; this allows every hyperlinear lamp group."
---
Let `A` and `H` be countable hyperlinear groups, and let `H` act on a countable set `X` so that every stabilizer is amenable. Then the
restricted wreath product `A wr_X H`, the semidirect product of the direct sum `A^(X)` with `H`, is hyperlinear.

In particular the regular wreath product `A wr H` is hyperlinear if and only if `A` and `H` are.

**More generally**, let `K` be any subgroup of a countable group `H`. If `A` and the amalgam `H *_K (K x Z)` are hyperlinear, then so is
`A wr_(H/K) H`.

**What is new.** For a sofic acting group and the regular action this is due to Hayes and Sale (https://arxiv.org/abs/1608.02610,
Theorem 4.3). For a sofic acting group and amenable stabilizers it follows from Gao, Kunnawalkam Elayavalli and Patchell
(https://arxiv.org/abs/2408.15470, Theorem 1.7, with https://arxiv.org/abs/2401.04945, Theorem 3.8); Theorem 3.8 also covers a
hyperlinear group with a sofic action on `X`. Here no soficity is assumed. Hyperlinear groups that are not sofic exist, by Burton and
Juschenko (https://arxiv.org/abs/2612.02968, preprint). Their examples are central quotients of sofic groups, and for those the regular
case was already on main (`wreath-over-central-quotient-is-hyperlinear`). Also on main were lamps of order two, for every subgroup `K` with
`H *_K (K x Z/2)` hyperlinear, and through the Gaussian crossed product all abelian lamps
(`binary-free-and-ordinary-coset-wreaths-share-hyperlinearity`). New here are nonabelian lamps, and a short self-contained proof.

Alekseev and Bradford (https://arxiv.org/abs/2601.18742, paragraph before Theorem 6.11) state the regular case for two hyperlinear groups
and attribute it to Hayes and Sale, whose theorem needs a sofic acting group. A web search on 2026-12-15, newest first and mostly in
abstracts and excerpts, found no proof. The proof here was refereed by two AI agents, one line by line and one looking for
contradictions with known results and for prior work, not by an outside expert.

**A second proof for the regular action.** For `A wr H` the free product `H * Z` is not needed: `wreath-products-of-hyperlinear-via-flat-matrices`
takes the small projection to be an explicit diagonal matrix, in a basis in which every matrix of the model of `H` has constant diagonal. That proof was refereed by one AI agent.

**In Lean.** The sentence "In particular the regular wreath product `A wr H` is hyperlinear if and only if `A` and `H` are" is proved in Lean
without extra hypotheses: `GroupApproximation.isHyperlinear_regularWreath_iff` in `GroupApproximation/Sofic/WreathHyperlinear/Endpoint.lean`,
by the second proof. It uses only the three standard axioms. The Lean proof does not cover actions with amenable stabilizers other than the
regular one, nor the general statement with the amalgam.

**Limits.** Amenability of the stabilizers cannot be dropped in general: there are residually finite `H` with a Kazhdan subgroup `K` for
which `Z/2 wr_(H/K) H` is not hyperlinear (`kun-thom-wreath-family-is-not-hyperlinear`, which rests on unrefereed 2026 sources). In that
case the amalgam in the general statement is not hyperlinear either.

**Idea.** Let each lamp act only on a projection of small trace `t`, chosen freely over `K`, and take the tensor power of order `lambda/t`.
Two lamps at different places overlap on trace `t^2`, which the tensor power cannot see, so they commute in the limit, while each lamp
alone keeps a trace near `exp(-lambda)`.
