---
rg: 2
id: op-hadwiger-covering-conjecture
kind: claim
title: Hadwiger's covering conjecture: every convex body in R^d is covered by 2^d smaller homothets, and only parallelotopes need that many
root: true
---
**Statement.** Let `d >= 2` and let `K ⊂ R^d` be a convex body (compact, convex, nonempty interior). Then `I(K) <= 2^d`, with equality iff `K` is a parallelotope (an invertible affine image of `[-1,1]^d`). Here `I(K)` is the illumination number, equal to the least number of sets `t + λK`, `0 < λ < 1`, that cover `K` ([[op-illumination-equals-covering]]).

**Open** for `d >= 4`, even without the equality case. For `d = 3` the bound is proved in a preprint, which leaves the equality case open. Literature checked 2026-12-15 and 2026-12-16.

| class | dimension | source |
|---|---|---|
| all bodies, with equality | `d = 2` | [[op-hadwiger-planar-levi]] |
| all bodies, bound only | `d = 3` | [[op-hadwiger-dimension-three]] |
| all bodies, fractional version with equality | all | [[op-hadwiger-fractional-bound]] |
| all bodies, `I(K) <= 2^d (d log d + d log log d + O(d))` | `d -> ∞` | [[op-hadwiger-fractional-bound]] |
| invariant under an irreducible finite reflection group, with equality | all | [[op-hadwiger-reflection-groups]] (proved here; no earlier result found for `A_d` with `d >= 4`, `D_d` with `d >= 5`, `E_6`, `E_7`, `E_8`) |
| 1-symmetric, with equality | `d >= 3` | [[op-hadwiger-one-symmetric]] |
| 1-unconditional, with equality | `d = 3, 4` | [[op-hadwiger-unconditional-dims-3-4]] |
| 1-unconditional with all extreme points in `{-1,0,1}^d`, bound only | `d <= 6`; all `d` for the flag ones and for binary matroids | [[op-hadwiger-zero-one-unconditional]], [[op-hadwiger-zero-one-largest-facet]] (proved here; no earlier result found for `d = 5, 6` in this generality) |
| 1-unconditional with all extreme points in `{-1,0,1}^d`, containing a coordinate cube of dimension `d-2`, bound only | all | [[op-hadwiger-zero-one-codim-two]] (proved here; no earlier result found for `d >= 7`) |
| smooth bodies (`I = d+1`) | all | Levi 1955 |
| strictly convex with an irreducible reflection group (`I = d+1`) | all | Schramm, Mathematika 35 (1988) |
| constant width | all | Schramm (`d >= 16`); for `d = 3`, `d = 4` and `5 <= d <= 15` see the references in Sun–Vritsiou, https://arxiv.org/abs/2407.11331, Introduction |
| zonoids and belt bodies | all | Martini; Boltyanski–Soltan; Boltyanski (references in the same Introduction) |
| cap bodies | all | Arman–Kaire–Prymak, https://arxiv.org/abs/2510.25968 |
| primitive polytopes (no facet inequality can be dropped without making the set unbounded), with equality | all | Ivanov, https://arxiv.org/abs/2607.08944, Theorem 2 (preprint) |
| bodies near the cube | all | Livshyts–Tikhomirov, https://doi.org/10.1007/s00454-019-00115-9 |

**What does not help.** `I(K × [-1,1]) = 2 I(K)`: a direction for `K × [-1,1]` at a point `(x,±1)` must have last coordinate of the right sign and first part illuminating `x`. So a body with `I(K) > 2^d` in one dimension gives such bodies in all higher dimensions, with a ratio `I/2^d` that does not decrease. Hence the bound for all large `d` is as hard as the bound for all `d`.
