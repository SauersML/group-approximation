---
rg: 2
id: gem-quiet-zone-rules-hold-in-every-group
kind: claim
title: The rules that fixed points of subgroups obey in sofic and linear sofic models are obeyed by a function on the subgroups of every group
---
**What it is for.** A wall. Suppose a proof that some group is not sofic, or not linear sofic, uses only the sizes of the common fixed sets
(or fixed spaces) of subgroups, and only the four rules below. Then the proof is wrong, because the rules can be satisfied in every group.

**The rules.** Let `G` be a group. A *noise* on `G` is a function `n` from the subgroups of `G` to `[0,1]` with `n(1) = 0` and, for all
subgroups `H, K`,
1. `n(gHg^-1) = n(H)` for all `g` in `G`;
2. `n(H) <= n(K)` if `H` lies in `K`;
3. `n(<H,K>) + n(H n K) <= n(H) + n(K)`, where `H n K` is the intersection;
4. for one constant `c > 0`: `n(<g>) >= c` for all `g` other than `1`.

**Statement.**
- (a) Every sofic group and every linear sofic group has a noise that comes from its models: for finitely generated `H`, `n(H)` is the limit
  of the share of points (of the dimension) that is not fixed by all generators of `H`. For other `H` take the supremum over the finitely
  generated subgroups of `H`.
- (b) Every group has a noise, with `c = 1/2`, namely `n(H) = 1 - 1/|H|`, where `1/|H| = 0` for infinite `H`.
- (c) Every group has a noise with `c = 1`, namely `n(1) = 0` and `n(H) = 1` for all other `H`.

The proof is the route `gem-quiet-zone-rules-hold-in-every-group-pf`.

**Where (b) and (c) come from.** For finite `H` the number `1/|H|` is the von Neumann dimension of the `H`-invariant vectors in `l^2(G)`, and for
infinite `H` there are no such vectors except 0. So (b) is the regular representation of `G`: infinite matrices with a trace. For countable `G`
the noise in (c) comes from a free action of `G` on a probability space. So a fifth rule that excludes a group must use that the number of
points, or the dimension, is finite.

**What it does not say.** It says nothing about proofs that use more than these rules, for example that the number of points is finite. It
says nothing about unitary models with the normalized Hilbert--Schmidt distance: there a matrix close to 1 may fix no vector, and (a) has no
such form.

## Attempts
- The hope was a pattern of conjugate subgroups for which rules 1 to 3 force `n = 0`, against rule 4. By (b) no group has such a pattern.
- What would revive it: a fifth rule that holds in all finite models and that both `1 - 1/|H|` and the noise in (c) break in some group. None is
  known to us.
- Related wall for ranks in characteristic zero: `c-linear-sofic-iff-bounded-dimension-large-characteristic`, item 3.
- Related inequality for rank functions on matrices over a ring: `sylvester-rank-functions-are-submodular-on-stacked-rows`.
