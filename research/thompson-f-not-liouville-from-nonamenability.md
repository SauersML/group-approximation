---
rg: 2
id: thompson-f-not-liouville-from-nonamenability
kind: route
title: "A Liouville measure averages to an invariant mean"
target: thompson-f-finite-entropy-walks-are-not-liouville
requires:
  - thompson-f-is-not-amenable
---

Let `m` be a probability measure on a countable group `G` whose support generates `G` as a semigroup, and suppose that all bounded harmonic functions are
constant. Then `G` is amenable: choose a mean `M` on bounded functions as a limit of the averages of `m, m*m, ...` up to order `N`. For bounded `f` put
`u(g) = M(h -> f(gh))`. Since `M` does not change when its argument is averaged over `m`, the function `u` satisfies `sum over s of m(s) u(gs) = u(g)`. So `u` is bounded
and harmonic, hence constant, and `M` is left-invariant.

`F` is not amenable (`thompson-f-is-not-amenable`), so no such measure on `F` is Liouville, with finite entropy or not. This is a classical remark of Furstenberg.
