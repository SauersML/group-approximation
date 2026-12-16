---
rg: 2
id: central-extension-commuting-permutation-test
kind: claim
title: A finite central extension of a finitely presented residually finite group is hyperlinear exactly when a finite system has approximate solutions in two commuting tuples of permutations, and left-right sofic exactly when almost commuting tuples suffice
distinct_from:
  central-extension-left-right-sofic-iff-char-splits: that is the statement for actions on probability spaces; this is the form with finitely many permutations of a finite set, for finitely presented quotients.
  hyperlinear-groups-are-left-right-sofic: that compares models by homomorphisms with almost multiplicative models for the left-right action of any group; this gives, for a finite central extension, one finite list of conditions that both kinds of model must satisfy.
  f2xf2-is-stable-in-finite-actions: that is the open statement that would make the two conditions here equivalent for every such extension.
---

Let `U = <a_1,...,a_k | r_1,...,r_l>` be a finitely presented group, `Z` a finite abelian group, and `1 -> Z -> E -> U -> 1` a central extension. Choose lifts of the `a_i` to `E`, and let `z_m` in `Z` be the value of the word `r_m` on these lifts.

For `eps > 0` consider permutations `a_1,...,a_k, b_1,...,b_k` of a nonempty finite set `V` and a function `h: V -> Z` such that each of the following holds for all `x` in `V` except at most `eps |V|`:

- (A) `a_i b_j x = b_j a_i x`, for all `i, j`;
- (B) `h(a_i b_i x) = h(x)`, for all `i`;
- (C) `h(r_m(a_1,...,a_k) x) = z_m h(x)`, for all `m`.

**Statement.**

1. Let `U` be left-right sofic. Then `E` is left-right sofic if and only if there are such `V`, `a`, `b`, `h` for every `eps > 0`.
2. Let `U` be hyperlinear. Then `E` is hyperlinear if and only if there are such `V`, `a`, `b`, `h` for every `eps > 0` in which every `a_i` commutes with every `b_j` exactly.

Both assumptions on `U` hold if `U` is residually finite.

**What this says.** For hyperlinear `U`, hyperlinearity and left-right soficity of `E` differ only in whether the two tuples commute or almost commute. If there is an `E` for which almost commuting tuples work and commuting ones do not, then `F_2 x F_2` is not stable in finite actions. If there is an `E` for which almost commuting tuples do not work either, then `F_2 x F_2` has a nonsofic action.

**A threshold.** If `U` is hyperlinear and there are almost commuting solutions for which `eps (log(|V|+2))^2` is arbitrarily small, then `E` is hyperlinear (`small-left-right-models-force-hyperlinearity`). So for an `E` that is not hyperlinear, almost commuting solutions have at least `exp(c eps^(-1/2)) - 2` points for some `c > 0`.

**What is open.** We do not know an `E` for which the two conditions differ, or one with `U` left-right sofic for which the condition in item 1 fails. The smallest test case known to us has nine conditions on four permutations (`psl2-half-triple-cover-nine-condition-test`). Others, listed in `central-extension-left-right-sofic-iff-char-splits`, are Hill's extensions over finite-index subgroups of `SL_d(Z)` and the quotients of Deligne's extension of `Sp(16,Z)`.

**Remark.** Conditions (A) to (C) do not ask that `r_m(a)` is close to the identity. Under (C) with `z_m` not 1 it moves almost every point.

**Credit.** This is a translation of `central-extension-left-right-sofic-iff-char-splits`. Models by commuting permutations for hyperlinear groups are in `hyperlinear-groups-are-left-right-sofic`; the main tool is Kirchberg's theorem on amenable traces.
