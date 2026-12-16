---
rg: 2
id: op-mahler-conjecture
kind: claim
title: Mahler's volume product conjecture holds in every dimension, in the symmetric and in the general form, with the equality cases
root: true
---
Let `n >= 1`. For a convex body `K ⊂ R^n` (compact, convex, nonempty interior) and `z in int K` let `(K-z)° = {y : y·(x-z) <= 1 for all x in K}`, let `K° = (K-0)°`, and let `|·|` be volume.

1. **Symmetric form.** If `K = -K`, then `|K| |K°| >= 4^n/n!`, with equality iff `K` is an invertible linear image of a Hanner polytope ([[op-mahler-symmetric]]).
2. **General form.** `inf_{z in int K} |K| |(K-z)°| >= (n+1)^{n+1}/(n!)^2`, with equality iff `K` is a simplex ([[op-mahler-general]]).

Both forms are claimed as theorems in two unrefereed preprints produced by an OpenAI model, dated 22 September and released 6 October 2026, with Lean proofs that were not run here; see the two nodes for the exact status. Mahler proved the inequalities for `n = 2` (1938/39).

| case | source |
|---|---|
| `n = 3`, symmetric, with equality | [[op-mahler-symmetric-dim-three]] (refereed) |
| `n = 3`, general, with equality | Chen–Li–Xi–Xu, https://arxiv.org/abs/2605.09334 (preprint) |
| unconditional bodies | Saint-Raymond; equality by Meyer and Reisner |
| zonoids | Reisner; Gordon–Meyer–Reisner |
| all `n`, both forms | the two preprints cited in the nodes above |

Consequences in the literature, both preprints and both conditional on part 1: Makai's inequality `|K| |(K-K)°| >= (n+1)/n!` (Lian–Xue, https://arxiv.org/abs/2610.34396) and Kalai's flag conjecture (Winter, https://arxiv.org/abs/2610.09990). Literature checked 2026-12-15.
