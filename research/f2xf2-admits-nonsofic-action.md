---
rg: 2
id: f2xf2-admits-nonsofic-action
kind: claim
title: F2 x F2 has an essentially free p.m.p. action that is not sofic
distinct_from:
  f2xf2-in-paunescu-class: that is the negation
  kun-thom-free-nonsofic-action: that is a nonsofic action of a Kazhdan group through a Kazhdan subgroup; this asks for one of a Haagerup group, which has no infinite Kazhdan subgroup
  mixing-free-nonsofic-action-of-sofic-group: that asks for a mixing nonsofic action of some sofic group; this fixes the group F2 x F2 and asks for any free nonsofic action
---

**OPEN.** `F_2 × F_2` admits an essentially free p.m.p. action that is not sofic
(Păunescu Definition 1.4). Since `F_2 × F_2` is residually finite, this would be a
nonsofic action of a sofic group with the Haagerup property.

## Attempts

* **Kun--Thom Theorem C.** Needs an infinite Kazhdan subgroup. `F_2 × F_2` has
  the Haagerup property, which passes to subgroups and excludes infinite Kazhdan
  groups. Co-induction from a subgroup needs a subgroup outside `𝒮`, and every
  subgroup is again Haagerup. Dies.
* **From a nonsofic lattice in a product of trees.** Live and conditional:
  `f2xf2-nonsofic-action-from-radu-lattice-nonsofic`. Any nonsofic cocompact
  lattice in `Aut(T_p) × Aut(T_q)` works, by
  `product-tree-lattices-in-paunescu-class-iff-f2xf2`.
* **From two square complexes without almost common covers (2026-12-16).** Live and conditional. If two finite square complexes over the same product of two regular trees of degrees at least 3
  have no almost common finite covers, this claim is true, by `leighton-with-few-mistakes-from-f2xf2` read backwards. The groups of both complexes can be residually finite, so this does not need a nonsofic lattice.
  *Where it stops:* no pair is known for which the answer is proved to be no, and a search that finds nothing does not count. The positive side is the open claim `leighton-with-few-mistakes-for-square-complexes`.
  *A caution (not reviewed):* a yes for `X` and `Y` gives finite models for some invariant measure on the space of coverings, perhaps not for the Haar measure. So it proves soficity of the Haar action only if the invariant measure is unique.
* **From any group measure equivalent to `F_2 × F_2` outside `𝒮`.** By
  `paunescu-class-is-measure-equivalence-invariant` one such group suffices, sofic
  or not, with the explicit transfer recorded there.
* **Mixing version (ex-tree-lattice-mixing, 2026-09-13).** `f2xf2-admits-mixing-nonsofic-action`
  implies this claim (`f2xf2-nonsofic-action-from-mixing-nonsofic-action`). It follows from
  `nonsofic-infinitely-transitive-tree-lattice`, but not from Radu's lattice as an induced
  action (`radu-lattice-induced-actions-are-never-mixing`).
* **From one group that is not left-right sofic (ga-actions, 2026-12-15).** Live. If a countable group `Q` is not left-right sofic, the
  generalized Bernoulli shift of `F × F'` over `Q` is not sofic, by `sofic-bernoulli-shift-forces-sofic-set-action`, and co-induction gives
  a nonsofic action of `F_2 × F_2`. No such `Q` is known; candidates are in `every-countable-group-is-left-right-sofic`.
  *Sharpened 2026-12-15:* `Q` cannot be hyperlinear, since hyperlinear groups are left-right sofic (`hyperlinear-groups-are-left-right-sofic`). For groups that
  are not hyperlinear, such as the binary Leavitt unit group (`binary-leavitt-unit-group-is-not-hyperlinear`), nothing is decided.
* **The Lean counterexample for commuting actions.** Does not apply. `commuting-sofic-actions-need-not-combine` uses a Kazhdan group, and
  its action becomes sofic when it is pulled back to a product of free groups (see the attempts of
  `product-of-free-groups-set-actions-are-sofic`).
* **A Kazhdan group acting inside (ga-actions, 2026-12-15).** Dies, also up to measure equivalence and restriction. `F_2 × F_2` has the
  Haagerup property, so no ergodic p.m.p. relation with infinite classes and property (T) has a cocycle into it with trivial kernel
  (`sofic-action-permanence-misses-kazhdan-groups`). So no orbit relation of a free action of `F_2 × F_2`, restricted to any set, contains
  the relation of a free action of a group with an infinite Kazhdan subgroup. Such nonsofic groups give no seed for
  `free-action-containing-nonsofic-group-relation-is-nonsofic`.
* **Relative property (T) (ga-actions, 2026-12-15).** Dies. A group with the Haagerup property has no infinite subgroup with relative
  property (T), and it has a mixing action with almost invariant
  sets of measure `1/2`. So for no infinite subgroup of `F_2 × F_2` are almost invariant sets close to invariant ones in all actions.
* **Nonsofic actions of `SL_d(Z)`, `d >= 6`, pulled back (ga-actions, 2026-12-15).** Dies. Thom's preprint gives nonsofic shifts over
  `Q/C`, `Q = SL_d(Z)` (`sl6z-has-nonsofic-doubles-and-mixing-actions`). Pulled back along `F → Q`, with `F'` acting trivially, they are sofic,
  because every action of a free group is. The same holds for stabilizers `C_1 × C_2`: the set is a product of an `F`-set and an `F'`-set.
  Only stabilizers of left-right type remain, by `product-free-set-actions-reduce-to-left-right-actions`.
* **A Kazhdan group acting through a quotient (ga-actions, 2026-12-15).** Live. For Hill's central extensions `E` of finite-index subgroups
  of `SL_d(Z)`, `E` is left-right sofic if and only if one explicit `Z/n`-valued equation has a solution on some sofic action of `F × F'`
  (`central-extension-left-right-sofic-iff-char-splits`). For `d >= 6` these `E` are not sofic, given Thom. The equation has a solution on an action that finite
  actions approximate if and only if `E` is hyperlinear, which is not known for these `E`. For a quotient of Deligne's extension of `Sp(16,Z)` a result announced by
  Dogon, with a theorem of Dogon and Vigdorovich, says that it is not. So for that `E` either there is no solution at all, which proves this claim, or `F × F'` is not stable in finite actions. The finite form is
  `central-extension-commuting-permutation-test`: `E` is hyperlinear if a finite system has approximate solutions in two commuting tuples of permutations, and
  left-right sofic if almost commuting tuples suffice. Thom's rigidity does not apply as it
  stands: it corrects models in which relators fix most points, and here the relators only have to preserve the function. What is missing
  is a reason why relators must fix most points in models of the two commuting free groups.
* **Solving the equation as in Pinke's unstable group (ga-actions, 2026-12-16).** Dead in this form. For an `E` that is not hyperlinear, a solution needs a sofic action
  that finite actions do not approximate. Pinke, https://arxiv.org/abs/2610.35841, has such an action for a residually finite group. There a finitely generated subgroup
  `H` is conjugate to a proper subgroup of itself, and a set is invariant under `H` but not under its normal closure. We need a function that is invariant under
  `P_E = {(u,u') : q(u) = q'(u')}` but not under `P`, which looks alike. The step that breaks: no finitely generated `L <= F × F'` is conjugate to a proper subgroup of itself.
  Proof: let `gLg^(-1) <= L`, and let `A`, `B` be the projections of `L`. They are finitely generated subgroups of free groups, which are subgroup separable, so `g_1 A g_1^(-1) <= A` gives
  equality, and the same for `B`. A nontrivial finitely generated subgroup of a free group has finite index in its normalizer. So for some `n >= 1` the element `g^n` is in `A × B`
  (if `A` or `B` is trivial, replace that coordinate of `g` by 1). `L ∩ (A × 1)` is normal in `A`, so `g^n L g^(-n) <= L` has the same intersection with `A × 1` and the same projection `B`, hence
  is `L`, and so `gLg^(-1) = L`. What would revive it: a sofic action that separates `P_E` from `P` by other means than nested conjugates.
* **A test case with no third outcome (ga-actions, 2026-12-16).** Live. Let `E_N` be the central extension of `PSL_2(Z[1/2])` by `Z/N` with the presentation
  `< x, y | x^2 y x^2 = y x^2 y, x y^2 x = y^2 x y^2, (x^2 y)^(3N) = 1 >`. If some `E_N` is not hyperlinear, this claim is true, because `PSL_2(Z[1/2])` is measure equivalent to `F_2 × F_2`
  (`psl2-half-triple-cover-nine-condition-test`). Here the alternative "or `F_2 × F_2` is not stable in finite actions" is not needed. *Where it stops:* it is not known whether `E_3` is hyperlinear.
  Nine conditions on four permutations decide it (`psl2-half-triple-cover-has-commuting-models`). Flexible Hilbert-Schmidt stability of `SL_2(Z[1/2])` would give a nonhyperlinear `E_N`.
* **Choosing the algebra freely (ga-actions, 2026-12-16).** Live, with a threshold. One `M` that is not Connes embeddable is enough, so we looked for one in which errors can be
  averaged. *What came out:* averaging over a random walk of the right moves shows that models of a left-right action with error `eps` and `eps (log n)^2 -> 0` on `n` points exist only
  in the hyperlinear or embeddable case (`small-left-right-models-force-hyperlinearity`). So for a bad `M` or a nonhyperlinear group all models are exponentially large. *Where it stops:*
  nothing bounds the size of a model from above. *Copies do not help directly:* in a product of `N` models the errors add up and so do the logarithms of the sizes, so `eps (log n)^2` grows like
  `N^3`. In a model of `N` commuting copies one move on all copies has a small error, but this does not make the error of a single copy `N` times smaller: the copies do not live on disjoint sets of points, and
  the bad points can be the same for all of them. *What would revive it:* a nonhyperlinear group whose self-similarity turns every good enough model with error `eps` on `n` points into one with error
  `eps/C` on about `n^D` points, `C > D^2`. That would prove this claim.
* **Finite models by averaging over colourings (ga-actions, 2026-12-16).** Dead for bad algebras, useful elsewhere. If one of the two free groups acts as a Bernoulli shift with finite base, the other can be
  corrected to commute exactly, whatever it does (`actions-bernoulli-on-one-factor-are-sofic`). Such actions are weakly contained in finite actions, so none of them has the Gaussian action of a bad `M` as a factor.
* **Deforming one free group to the trivial action (ga-actions, 2026-12-16).** Dead in this form. In the operator norm every pair of commuting tuples of unitaries is approximated by almost commuting
  matrices (Ozawa, https://arxiv.org/abs/1211.2712). *Where it breaks:* this controls the state of single vectors. A sofic model must be right at most points, and the construction gives no such control.
* **What any proof must provide (ga-actions, 2026-12-15).** Live. An action is nonsofic if and only if, for one `c > 0` and every `n`, the models of ONE
  free factor on `n` points carry Lipschitz functions that the generators of the other factor push up by `c` in total
  (`nonsofic-f-x-f-actions-have-lipschitz-certificates`). Functions that depend continuously, with one modulus, on statistics of a fixed radius never
  work. No candidate function is known. If there is a nonsofic action, there are some arbitrarily close to the trivial action.
* **Gaussian left-right actions (ga-actions, 2026-12-15).** Live, with a named test case. Let `M` be a finite von Neumann algebra generated by the image of `F_2`. The
  Gaussian action of `F_2 × F_2` on `L^2(M)` by left and right multiplication is weakly contained in finite actions if and only if `M` is Connes embeddable
  (`gaussian-left-right-action-finite-iff-ce`). By the negative solution of the Connes embedding problem there is such an `M` that is not. Its action is either
  not sofic, which proves this claim after taking the product with the profinite completion to make it free, or it shows that `F_2 × F_2` is not stable in finite actions. *Where it stops:* the theorem excludes models that are
  actions of `F_2 × F_2`, and soficity allows maps that are only almost multiplicative. *What would finish it:* a way to replace two almost commuting
  permutation actions of `F_2` by commuting ones, changing the statistics of finitely many given sets by little. For all almost commuting pairs this is
  `f2xf2-is-stable-in-finite-actions`.
