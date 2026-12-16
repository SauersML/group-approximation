VERDICT: correct
REVIEWER: ga-side-b-referee
PROVER: ga-recognize

The reviewer is an AI agent, not an outside expert. This review is about the final text of 2026-12-15, after the repair below.

## What was checked

- **The deduction.** The target says that the set of finite presentation codes of hyperlinear groups is not computable. The first sentence of item 1 of `hyperlinear-recognition-side-b-holds` says the same. Correct.
- **No circle.** The premise rests on `brin-2v-tracial-collapse` and `approximation-property-recognition-dichotomy`. Following `requires` on main, neither depends on `hyperlinear-recognition-undecidable` or on `non-hyperlinear-group`. The existing route `non-hyperlinear-from-hyperlinear-recognition-undecidable` goes from the target to `non-hyperlinear-group`, which is not used here.
- **The comparison with the Leavitt route.** That route does use the Leavitt unit group, Liu's manuscript of September 2026 and arXiv:2609.08428.

## Problem found, and what was done

**Repaired.** The first version said that the route does not use property (T) or a preprint of 2026. This is true of the seed `2V`. It is not true of everything the route requires on main:

- `second-level-rice-theorem-proof` requires `arbitrary-forbidden-seed-hereditary-property-switch`, whose proof requires `fixed-mark-query-enumerated-second-level-complete`, whose proof requires `literal-central-mark-corona-invisible`. That is proved from `kazhdan-clifford-non-mf-construction`, which rests on `kazhdan-asymptotic-commutant-transport`, a statement about property (T) groups.
- The same proof cites a Higman embedding from arXiv:2507.04347v8, a version of June 2026.

Neither is needed for undecidability on finite presentations, which the direct paragraph of the first route proves from the seed and the Adian-Rabin theorem. The text now says this about the seed only, in the words I asked for:

"The seed `2V` does not use the Leavitt unit group, property (T) or a preprint of 2026, unlike the seed of `hyperlinear-undecidable-from-leavitt-negative-seed`. From the seed, the target follows by the Adian-Rabin theorem alone; see the last paragraph of `hyperlinear-recognition-side-b-from-brin-2v`."

## Weakest point

The same as for the first route: the proof for `2V` has had one AI referee and no outside expert.

## What was not checked

The proof for `2V`, the Lean files, and the internal proofs of the nodes named above.
