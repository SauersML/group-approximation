---
rg: 2
id: virasoro-constraints-pass-to-projective-bundles
kind: claim
title: If the Gromov-Witten invariants of a smooth projective complex variety B satisfy the Virasoro constraints, so do those of the projectivization of every algebraic vector bundle of rank at least two on B (OpenAI)
distinct_from:
  virasoro-constraints-for-complete-intersections: that page proves the constraints for one family of varieties; this one passes them from a base to a projective bundle
---

**ESTABLISHED (literature import)** by `virasoro-constraints-pass-to-projective-bundles-citation`. The result is OpenAI's, not ours.

For a smooth connected projective complex variety `Y` let `Z_Y` be the generating function of all its descendant Gromov--Witten invariants, for all genera, all classes of curves in `H_2(Y, Z)` and arbitrary classes in the cohomology of `Y`, also of odd degree. `Y` *satisfies the Virasoro constraints* if `L_k Z_Y = 0` for all `k >= -1`, where `L_k` are the Virasoro operators of `Y`, in the form that uses the first Hodge degree `p` of a class of type `(p,q)`.

**Theorem.** Let `B` be a smooth connected projective complex variety, `E` an algebraic vector bundle of rank at least 2 on `B`, and `P(E)` the bundle of lines in the fibres of `E`. If `B` satisfies the Virasoro constraints, then so does `P(E)`.

`E` need not split, and no positivity is asked for.

**What it gives us.**

- *Towers.* By `virasoro-constraints-for-complete-intersections` the constraints hold for every smooth complete intersection in a projective space. So they hold for every tower of projective bundles of vector bundles of rank at least 2 that starts with one of positive dimension: apply the theorem once for each step.

**What it does not say.** The converse, from `P(E)` to `B`, is not claimed, and neither is the conjecture for all smooth projective varieties.

Source: OpenAI, *Virasoro Constraints under Projectivization*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Virasoro-Constraints-under-Projectivization-October-5-2026
