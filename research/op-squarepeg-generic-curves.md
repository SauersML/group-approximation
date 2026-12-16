---
rg: 2
id: op-squarepeg-generic-curves
kind: claim
title: An open and dense set of Jordan curves, described by special trapezoids, inscribes squares
---
**Definition (Matschke).** Let `gamma: S^1 = R/Z -> R^2` be continuous and injective. An inscribed quadrilateral given by parameters `x1, x2, x3, x4` in cyclic order is a
*special trapezoid of size* `eps` if `x4 - x1 = eps` (arc from `x1` through `x2, x3` to `x4`), its three sides `gamma(x1)gamma(x2)`, `gamma(x2)gamma(x3)`,
`gamma(x3)gamma(x4)` have the same length `a`, the side `gamma(x4)gamma(x1)` has length `b < a`, and its two diagonals have the same length.

**Statement (Matschke).**

1. If for some `eps` in `(0,1)` the curve `gamma` inscribes no special trapezoid of size `eps`, then `gamma` inscribes a square.
2. The set of the curves in item 1 contains an open and dense subset of the space of all injective continuous maps `S^1 -> R^2` with the uniform topology, and this subset
   contains all locally monotone curves.
3. If `gamma_0` is a `C^2` embedding of the circle with curvature at most `k`, then every continuous injective `gamma` at uniform distance less than `1/(4k)` from `gamma_0`
   inscribes a square.

**Source.** B. Matschke, *On the Square Peg Problem and its relatives*, arXiv:1001.0186v2, Corollaries 2.10, 2.12, 2.13 and Theorem 1.4; Trans. Amer. Math. Soc. 375 (2022), 6255-6280,
https://doi.org/10.1090/tran/8649. (Corollary 2.12 says that the set itself is open. We state less, because the short argument given there needs the inequality `b < a` to be kept
in the limit.)

**What it means here.** A Jordan curve without a square has, for every `eps` in `(0,1)`, an inscribed special trapezoid of size `eps`; so it has them at every scale. The curves without a
square, if there are any, form a nowhere dense set.
