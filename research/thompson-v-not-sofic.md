---
rg: 2
id: thompson-v-not-sofic
kind: claim
title: Thompson's group V is not sofic
refuted_by:
  - thompson-v-is-sofic
distinct_from:
  thompson-v-not-hyperlinear: that is the stronger normalized-HS statement, which implies this one; this is the Hamming statement, which a hyperlinear V could still satisfy.
  thompson-v-not-lef: that excludes exact finite local embeddings, classically; this excludes approximate permutation models, which is open.
  openai-leavitt-unit-nonsofic: that is the first nonsofic group, produced by the Kazhdan compression mechanism; this would be a nonsofic group containing no infinite Kazhdan subgroup.
---

**REFUTED (2026-12-15)** by `thompson-v-is-sofic` (arXiv:2610.25415, an unrefereed 2026 preprint). The statement and notes below are kept as history.

Thompson's group `V = G_(2,1)` admits no injective homomorphism into
the universal sofic group.

## One-word Hamming form

Let `sigma_n` be permutation models of one finite presentation of `V` with
normalized Hamming relator defect tending to zero. Along an ultrafilter,
`g -> lim_omega |Fix(sigma_n(g))|/n` is a normalized positive-definite class
function, hence a character. By `thompson-v-character-simplex` it equals
`t tau_reg + (1-t) tau_triv`: every nontrivial word moves the same proportion
`t` of points. If `t > 0` the ultraproduct homomorphism is nontrivial, hence
injective by simplicity, and `V` is sofic. Restricting to the approximately
invariant free part yields models with `t = 1`. Consequently this claim holds
exactly when, for one fixed word `w != 1`, there is `epsilon > 0` such that
`w` moves at most a `1 - epsilon` proportion of points in every model of small
enough defect, and then the proportion tends to `0`.

## Scope

This claim would give a nonsofic group with no infinite Kazhdan subgroup
(Farley's Haagerup property for `V`). No mechanism in this graph produces
that. The OpenAI criterion, Kun--Thom Theorem A and Fournier-Facio's
torsion-free example all rest on property (T). A proof would therefore be a
second nonsoficity mechanism, the other open lane for which is
`nonsofic-hyperbolic-group`.

## Attempts

- **Kazhdan compression criterion.** It dies at the hypothesis: there is no
  infinite Kazhdan subgroup inside `V`.
- **Loeb-space support calculus.** Take the ultraproduct action of a sofic
  model and, for a proper cylinder `C`, let `E_C` be the set of points moved
  by the rigid stabilizer `V_C`. Conjugation makes all `lambda(E_C)` equal,
  and nesting `C' < C` gives `E_(C') < E_C`, so every `E_C` is one set a.e.
  By the one-word form it is the free part. Commuting subgroups with disjoint
  supports then both act freely on the same set, which is allowed. So the
  measure-level cylinder structure carries no contradiction, and the Cantor
  compressibility of `V` does not survive into sofic limits.
- **Surjunctivity.** A non-surjunctive `V` would be nonsofic (Gromov--Weiss),
  and surjunctivity passes to subgroups, so it would also refute Gottschalk
  over the Leavitt unit group. But the compressibility of `V` acts on the
  Cantor set, not on configurations `A^V`, and no candidate automaton over
  `V` is recorded. The negative Leavitt lane is
  `leavitt-unit-group-nonsurjunctive`.
- **Permutation stability.** Equivalent to this claim, by
  `thompson-v-sofic-iff-not-permutation-stable`. A proof must show that every almost-homomorphism
  of `V` into symmetric groups is close to the trivial one.
  - Bradford (arXiv:2211.15249v2, p. 4) reads his local stability theorem for derived subgroups
    of full groups of minimal subshifts as evidence that `V` is stable.
  - That theorem goes through his IRS criterion for amenable groups (Theorem 1.7) and Zheng's IRS
    classification, and `V` is not amenable.
  - No stability technique for a nonamenable group without finite quotients is recorded
    (`research/artifacts/thompson-v-soficity-stability-and-full-groups-2026-09-12.md`, Section 2).
- **Through Thompson's F (2026-09-12, lane `ex-thompson-v-soficity`).** `F <= V`, so
  `thompson-f-is-not-sofic` gives this claim (route `thompson-v-not-sofic-from-f-not-sofic`). By
  `thompson-f-sofic-iff-relator-system-unstable`, that premise is equivalent to Arzhantseva--Păunescu's
  Open problem (arXiv:1410.2626v2, p. 3): permutation pairs that satisfy the two relators of `F` up to
  `o(1)` in Hamming distance almost commute, uniformly in the size.
  - This is the weakest finitary target recorded for this claim: two permutations and three words.
  - Mechanism: fixed-point characters of `F` are `t tau_reg + (1-t) chi_ab`, and `Z^2` is
    permutation stable.
- **Action form.** `thompson-v-cantor-pair-bernoulli-action-is-not-sofic` is implied by this claim. It
  is the Kun--Thom Corollary D statement for the Haagerup infranormal pair `(V, V_[0])`, so it is a
  possible stepping stone.
- **Finite-subgroup rounding and gluing (2026-09-13, lane `solve-v-collapse`).** By
  `thompson-v-sofic-iff-s4-s3-gluings-nearly-fix-long-words`, every sofic approximation rounds to a
  free gluing of an `S4`-set and an `S3`-set along `a = (00 01)`. So this claim holds exactly when
  some `epsilon_0 > 0` works for all `L` and all `nu in C2 wr S_(L/2)`: on `(a_0, b_0, nu^-1 c_0 nu)`,
  one of the four long words of (2.4) moves at least `epsilon_0 L` points.
  - **The rounding carries no obstruction.** It removes only the finite subgroups. Every remaining
    difficulty sits in the four words (`thompson-v-is-a-four-relator-quotient-of-s4-amalgam-s3`).
  - **Numerics give no evidence.** Annealing over `nu`
    (`research/artifacts/thompson-v-free-gluing-annealing-2026-09-13.md`) solves a planted `S5`
    control only at `L = 48`. So its plateaus up to `L = 960` do not support this claim.
