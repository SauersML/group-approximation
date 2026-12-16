---
rg: 2
id: non-separative-exchange-ring-from-finite-corner
kind: route
title: "A finite simple algebra of real rank zero with an infinite 2x2 matrix algebra is an exchange ring and not separative"
target: a-simple-exchange-ring-is-not-separative
requires:
  - stw29-rr0-mixed-simple-algebra-exists
  - stw29-counterexample-level-two-fingerprint
---

By `stw29-rr0-mixed-simple-algebra-exists` some simple C\*-algebra of real rank zero has a nonzero finite and an infinite projection. By
`stw29-counterexample-level-two-fingerprint` there is then a simple unital `C` of real rank zero that is finite while `M_2(C)` is infinite.
By part (a) of that page `M_2(C)` is properly infinite, and by part (d) `C` is an exchange ring that is not separative.

For the reader here is the computation. Let `u = [1_C]`. As `2u` is properly infinite, `2u = 4u + w` for some `w`. Put `y = 3u + w`. Then
`u + y = 4u + w = 2u` and `2y = 6u + 2w = 2u + (4u + w) + w = 4u + w = 2u`. So `2u = u + y = 2y`. If `y` were equal to `u`, then
`u = u + (2u + w)` and `1_C` would be infinite.
