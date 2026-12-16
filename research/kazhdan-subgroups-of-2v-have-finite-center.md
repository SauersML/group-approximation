---
rg: 2
id: kazhdan-subgroups-of-2v-have-finite-center
kind: claim
title: "Every subgroup of the Brin group 2V with property (T) has finite center"
distinct_from:
  kazhdan-subgroups-of-brin-thompson-groups-have-finite-center: "that is the same statement for all nV together, which is false for large n; this is the case n = 2, which stays open"
  kazhdan-central-elements-of-2v-have-slope-free-periodic-points: "that is a partial result on this question"
  kazhdan-central-aperiodic-parts-in-2v-carry-no-measure: "that is a partial result on this question"
---

**OPEN.** If `K` is a subgroup of `2V` with property (T), then the center of `K` is finite.

**What is known.**
- For `V` it is true, because Kazhdan subgroups of `V` are finite (`thompson-v-has-haagerup-property`).
- For `nV` with `n` large it is false (`kazhdan-infinite-center-subgroups-of-brin-groups`). That example lives in `(n+1)V` and needs property (T) for `nV`. For `2V` it would need
  property (T) for `V`, which fails.
- A central element of infinite order in a Kazhdan subgroup of `2V` has slope zero at all its periodic points (`kazhdan-central-elements-of-2v-have-slope-free-periodic-points`), and its
  aperiodic part carries no invariant measure (`kazhdan-central-aperiodic-parts-in-2v-carry-no-measure`).

## Attempts

1. **Carry the counterexample for large `n` over to `2V` (2026-12-15, ga-cite-groups). Fails at the first step.** The construction puts integer-valued maps on
   the space of `nV` into one extra Cantor coordinate. To land in `2V` it has to start from `V`, so the group is `LC(C,Z) x| V`. No infinite subgroup `K` of
   that group has property (T):
   - The image of `K` in `V` has property (T), so it is finite (`thompson-v-has-haagerup-property`).
   - So `K` has an abelian subgroup of finite index and is amenable. An amenable group with property (T) is finite.

   *What would revive it:* a central element of infinite order in a Kazhdan subgroup of `2V` that does not come from one extra coordinate over `V`.
2. **Periodic points of a central element (2026-09-18, lane bh-free-38). Partial.** `kazhdan-central-elements-of-2v-have-slope-free-periodic-points` rules out
   every periodic point with nonzero slope. The argument stops at slope zero, because the slope is the only invariant it uses.
3. **The aperiodic part (2026-09-18, lane bh-free-38). Partial.** `kazhdan-central-aperiodic-parts-in-2v-carry-no-measure` shows that this part is not empty and
   carries no invariant measure. That does not contradict property (T) by itself. *What would revive it,* as recorded there: a commensurated set built from
   the exponent sums, a closing lemma at the reading scale, or an invariant measure
   found by other means, for example from an invariant mean.
