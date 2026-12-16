---
rg: 2
id: op-mahler-symmetric
kind: claim
title: Every origin-symmetric convex body in R^n has volume product at least 4^n/n!, with equality exactly for linear images of Hanner polytopes
---
Conventions: a convex body is a compact convex set with nonempty interior; `|·|` is volume; `K° = {y : y·x <= 1 for all x in K}`.

**Statement.** Let `n >= 1` and let `K ⊂ R^n` be a convex body with `K = -K`. Then `|K| |K°| >= 4^n/n!`. Equality holds iff `K` is an invertible linear image of a Hanner polytope.

Hanner polytopes: a centred nondegenerate interval is one; if `H_1 ⊂ R^k`, `H_2 ⊂ R^l` are Hanner polytopes, so are `H_1 × H_2` and `conv((H_1×0) ∪ (0×H_2))`.

**Status of the source (checked 2026-12-15).** An unrefereed preprint, produced by an OpenAI model and naming no human author, dated 22 September 2026 and released 6 October 2026. No refereed version and no published complete expert check was found. OpenAI also published a Lean 4 proof; the formal statements (statements only) are in https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges and the proofs in `lean/OAI/Analysis/Mahler` and `lean/OAI/Geometry/Convex/GeneralMahler` of the same repository. A third-party re-run of the Lean comparator reports that it is accepted: https://github.com/mathcommunity/oai-math-revised/blob/main/docs/LEAN_CHECKS.md . Here only the formal statements were read; nothing was compiled.
