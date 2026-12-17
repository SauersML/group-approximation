---
rg: 2
id: gem-quiet-zone-rules-hold-in-every-group-pf
kind: route
title: Count the union of two fixed sets, or the sum of two fixed spaces, and compare the index of the intersection
target: gem-quiet-zone-rules-hold-in-every-group
requires: []
---
Notation and the four rules are as in the claim. `H n K` is the intersection.

**(a) Models give a noise.** Fix models with a separation constant `c > 0` that does not depend on the element, and take limits along an
ultrafilter. (For sofic models `c` can be taken close to 1, for rank models `1/4`, by the known amplification.)

- *Independence of the generators, rule 2.* A word of fixed length in the generators of `H` agrees with its model outside a share `o(1)` of the
  points (of the dimension). So what is fixed by all generators is fixed by the word, up to `o(1)`. Hence `n(H)` does not depend on the generators,
  and `n(H) <= n(K)` if `H` lies in `K`.
- *Rule 1.* The model of `g` carries the fixed set of `H` onto that of `gHg^-1`, up to `o(1)`.
- *Rule 3.* Let `H_0, K_0, L` be finitely generated subgroups of `H`, `K` and `H n K`. Replace `H_0` by `<H_0, L>` and `K_0` by `<K_0, L>`; so we may
  assume that `L` lies in both. `Fix(<H_0,K_0>)` is the intersection of `Fix(H_0)` and `Fix(K_0)`, and `Fix(L)` contains both, up to `o(1)`. Counting
  a union of two sets, or the dimension of a sum of two spaces, gives
  `n(<H_0,K_0>) + n(L) <= n(H_0) + n(K_0) <= n(H) + n(K)`.
  Every finitely generated subgroup of `<H,K>` lies in some `<H_0,K_0>`, and both terms on the left grow with `H_0`, `K_0` and `L`. So both suprema
  can be taken at the same time, and rule 3 follows.
- *Rule 4* is the separation.

**(b) The noise `1 - 1/|H|`.** Rules 1 and 2 are clear, and `n(<g>) >= 1/2` for `g` other than `1`. Rule 3 says
`1/|H| + 1/|K| <= 1/|H n K| + 1/|<H,K>|`. If one of `H, K` contains the other, both sides are equal. If not, `H n K` has index at least 2 in both, so
each term on the left is at most half of `1/|H n K|`. This holds for infinite subgroups too, with `1/|H| = 0`.

**(c) The noise that is 1 on every nontrivial subgroup.** Rules 1, 2 and 4 are clear. Rule 3: if `H` and `K` are both nontrivial, the right side
is 2 and the left side is at most 2. If one of them is trivial, both sides are equal. QED
