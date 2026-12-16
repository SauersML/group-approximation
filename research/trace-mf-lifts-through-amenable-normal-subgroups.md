---
rg: 2
id: trace-mf-lifts-through-amenable-normal-subgroups
kind: claim
title: Trace-preserving MF of the reduced C-star algebra lifts from an exact quotient through an amenable normal subgroup that is tracially visible in operator norm
distinct_from:
  reduced-mf-finite-amenable-radical-is-hyperlinear: that extracts hyperlinearity from reduced MF; this produces reduced MF of an extension from reduced MF of the quotient.
  mf-min-tensor-exact-mf-is-mf: that is permanence of MF under spatial tensor products; this uses the same exactness step for an algebra that is only embedded in such a tensor product, and it keeps track of the trace.
---

**Definition.** Let `G` be a countable group. Call `G` *reduced trace-MF* if there are maps `theta_n : G -> U(d_n)` such that

1. `||theta_n(gh) - theta_n(g) theta_n(h)|| -> 0` for all `g, h` in `G`;
2. `||sum_g x_g theta_n(g)|| -> ||x||` for every `x` in `C[G]`, with the norm of `C*_r(G)` on the right;
3. `tr theta_n(g) -> 0` for every `g != 1`, with `tr` the normalized trace.

Then `C*_r(G)` embeds in `prod M_(d_n) / sum M_(d_n)`, so it is MF, and the canonical trace is the limit of the normalized traces.

**Statement.**

(a) Let `G` be a countable group. If `C*_r(G)` is MF and the amenable radical of `G` is trivial, then `G` is reduced trace-MF.

(b) Let `E` be a countable group, `N` an amenable normal subgroup, `S = E/N`. Assume:

* `C*_r(S)` is exact, and `S` is reduced trace-MF;
* there is a sequence of maps `rho_i : E -> U(D_i)` with `||rho_i(gh) - rho_i(g) rho_i(h)|| -> 0` for all `g, h` in `E`, and `tr rho_i(n) -> 0` for every `n != 1` in `N`.

Then `E` is reduced trace-MF.

Nothing is assumed about how `rho_i` compares with the regular representation: the norms come from the quotient.
