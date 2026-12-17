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

**Argument for (a).** Fix models with a separation constant `c` and take limits along an ultrafilter. A word of fixed length in the generators
of `H` agrees with its model outside a share `o(1)`. So a point fixed by the generators is fixed by the word, up to a share `o(1)`; hence `n(H)`
does not depend on the generators, and rule 2 holds. Conjugation by the model of `g` moves the fixed set of `H` onto that of `gHg^-1`, up to
`o(1)`; this is rule 1. For rule 3 let `H, K` be finitely generated and `L` a finitely generated subgroup of the intersection. Then
`Fix(<H,K>)` is the intersection of `Fix(H)` and `Fix(K)`, and `Fix(L)` contains both up to `o(1)`. Counting a union of sets, or the
dimension of a sum of spaces, gives `n(<H,K>) + n(L) <= n(H) + n(K)`. Take the supremum over `L`, then over the finitely generated subgroups of
`H` and `K`. Rule 4 is the separation.

**Argument for (b).** Rules 1, 2 and 4 are clear. Rule 3 says `1/|H| + 1/|K| <= 1/|H n K| + 1/|<H,K>|`. If one of the two subgroups contains the
other, both sides are equal. If not, the intersection has index at least 2 in both, so each term on the left is at most half of
`1/|H n K|`.

**What it does not say.** It says nothing about proofs that use more than these rules, for example that the number of points is finite. It
says nothing about unitary models with the normalized Hilbert--Schmidt distance: there a matrix close to 1 may fix no vector, and (a) has no
such form.

**Status.** Both arguments are written out above. There is no route and no written review yet.

## Attempts
- The hope was a pattern of conjugate subgroups for which rules 1 to 3 force `n = 0`, against rule 4. By (b) no group has such a pattern.
- What would revive it: a fifth rule that holds in all finite models and that `1 - 1/|H|` breaks in some group. None is known to us.
- Related wall for ranks in characteristic zero: `c-linear-sofic-iff-bounded-dimension-large-characteristic`, item 3.
- Related inequality for rank functions on matrices over a ring: `sylvester-rank-functions-are-submodular-on-stacked-rows`.
