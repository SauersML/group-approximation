---
rg: 2
id: op-mahler-general
kind: claim
title: Every convex body in R^n has volume product at least (n+1)^(n+1)/(n!)^2, with equality exactly for simplices
---
Conventions: a convex body is a compact convex set with nonempty interior; `|·|` is volume; `K° = {y : y·x <= 1 for all x in K}`.

**Statement.** Let `n >= 1` and let `K ⊂ R^n` be a convex body. Then `inf_{z in int K} |K| |(K-z)°| >= (n+1)^{n+1}/(n!)^2`. Equality holds iff `K` is a simplex.

**Status of the source (checked 2026-12-15).** An unrefereed preprint, produced by an OpenAI model and naming no human author, dated 22 September 2026 and released 6 October 2026. No refereed version and no published complete expert check was found. OpenAI also published a Lean 4 proof; the formal statements (statements only) are in https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges and the proofs in `lean/OAI/Analysis/Mahler` and `lean/OAI/Geometry/Convex/GeneralMahler` of the same repository. A third-party re-run of the Lean comparator reports that it is accepted: https://github.com/mathcommunity/oai-math-revised/blob/main/docs/LEAN_CHECKS.md . Here only the formal statements were read; nothing was compiled.
