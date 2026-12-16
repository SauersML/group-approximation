---
rg: 2
id: op-squarepeg-root-from-zero-wild-index
kind: route
title: If no odd number of squares is lost at wild points, every Jordan curve inscribes a square
target: op-squarepeg-every-jordan-curve
requires: [op-squarepeg-local-index-of-wild-set, op-squarepeg-wild-index-always-zero]
---
Let `J` be a Jordan curve without an inscribed square. Then it has no cyclic square, so by `op-squarepeg-local-index-of-wild-set` `i_J(B) = 1`. But `op-squarepeg-wild-index-always-zero` gives
`i_J(B) = 0`. So every Jordan curve inscribes a square.

The second premise is refuted. The route is kept to record that the plain mod 2 count cannot work, and where it breaks: at a single spiral point of a curve of finite length.
