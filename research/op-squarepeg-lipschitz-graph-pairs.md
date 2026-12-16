---
rg: 2
id: op-squarepeg-lipschitz-graph-pairs
kind: claim
title: A Jordan curve made of two graphs with Lipschitz constant less than one plus the square root of two inscribes a square
---
**Statement (Tao for constant less than 1; Greene and Lobb).** Let `f, g: [0,1] -> R` be Lipschitz functions with constants less than `1 + sqrt 2`, `f(0) = g(0)`, `f(1) = g(1)` and
`f(t) > g(t)` for `0 < t < 1`. Then the Jordan curve formed by the two graphs inscribes a square. More generally, for `0 < theta <= pi/2` it inscribes a rectangle whose diagonals
meet at the angle `theta` if the Lipschitz constants are less than `tan((theta + pi)/4)`.

**Sources.** T. Tao, *An integration approach to the Toeplitz square peg problem*, arXiv:1611.07441, Theorem 1.2; Forum Math. Sigma 5 (2017), e30. J. E. Greene, A. Lobb, *Square pegs between two graphs*, arXiv:2407.07798v1,
Theorem A and Corollary B; Comment. Math. Helv., published online 2026, https://doi.org/10.4171/cmh/619.

The curves have finite length, so the statement also follows from `op-squarepeg-liouville-regular`.
