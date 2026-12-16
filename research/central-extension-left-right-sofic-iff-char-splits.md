---
rg: 2
id: central-extension-left-right-sofic-iff-char-splits
kind: claim
title: A finite central extension of a left-right sofic group is left-right sofic exactly when one homomorphism from a fibre product of free groups to the kernel becomes a coboundary on a sofic action, and, if the quotient is hyperlinear, hyperlinear exactly when finite actions approximate such an action
distinct_from:
  hs-stability-forces-nonhyperlinear-central-extension: that is a sufficient condition for an extension not to be hyperlinear; this translates hyperlinearity into an equation on actions of a product of free groups.
  every-countable-group-is-left-right-sofic: that is the open statement for all groups; this gives an exact test for finite central extensions, among them, given Thom's preprint, nonsofic ones.
  op-finite-extension-sofic-iff-section-action-sofic: that is the one-sided version, for soficity of the group itself; this is two-sided and concerns left-right soficity.
  stable-finite-actions-extension-sofic-iff-class-norm-vanishes: that concerns soficity of an extension of a group that is stable in finite actions; this concerns left-right soficity, with no stability assumption.
  mikhailova-left-right-soficity-is-one-color-code: that is a criterion for every group in terms of colorings; this uses the central extension to reduce it to one equation with values in a finite group.
---

A countable group `Q` is left-right sofic if the action of `F x F'` on the set `Q` by left and right multiplication through free covers `F -> Q`, `F' -> Q` is sofic. This follows if the action of `Q x Q` on `Q` is sofic.

Let `1 -> Z -> E -> U -> 1` be a central extension of countable groups with `Z` finite, and `U` left-right sofic, for example residually finite (Gao, https://arxiv.org/abs/2402.17150, Proposition 12). Let `q: F -> E` and `q': F' -> E` be epimorphisms from countable free groups, `G = F x F'`, and

`P = {(u,u') in G : q(u) Z = q'(u') Z}`, `chi: P -> Z`, `chi(u,u') = q(u) q'(u')^(-1)`.

**Statement.** `chi` is a homomorphism, and the following are equivalent.

1. The left-right action of `G` on `E`, `(u,u').e = q(u) e q'(u')^(-1)`, is sofic.
2. There are a sofic p.m.p. action of `G` on some `(X,mu)` and a measurable `h: X -> Z` with `h(px) = chi(p) h(x)` for every `p` in `P` and almost every `x`.
3. The action of `G` co-induced from the action of `P` on `Z` by translation through `chi` is sofic.

Item 1 does not depend on the choice of `q` and `q'`: lift one free cover to another and pull back. So it says that `E` is left-right sofic.

**The action in item 3, seen directly.** It is the action of `G` on the compact space of all sections `s: U -> E` of `E -> U`, with the measure invariant under changing the values of `s` by elements of `Z`, given by

`((u,u').s)(x) = q(u) s(q(u)^(-1) x q'(u')) q'(u')^(-1)`.

So `E` is left-right sofic if and only if the two-sided action on its sections is sofic. A form with finitely many permutations is `central-extension-commuting-permutation-test`.

**When the equation is the same as hyperlinearity.** Let `U` be hyperlinear, for example residually finite. The following are equivalent.

4. `E` is hyperlinear.
5. Item 2 holds with an action of `G` that is weakly contained in finite actions.
6. The co-induced action in item 3 is weakly contained in finite actions.

So hyperlinearity of `E` gives a solution of the equation in item 2. Conversely, suppose that the equation has a solution on some sofic action and `E` is not hyperlinear. Then `G` is not stable in finite actions. If `G` is stable in finite actions, items 1 to 6 are all equivalent.

**Why it matters for `F_2 x F_2`.** If `E` is not left-right sofic, then `F_2 x F_2` has a nonsofic action, and item 3 names one. By item 4 such an `E` is not hyperlinear. So every `E` that is not hyperlinear, with `U` hyperlinear, names a test action: either item 3 is a nonsofic action, or `G` is not stable in finite actions. That one of the two happens for `F_2 x F_2` is already known (Gohla and Thom, https://arxiv.org/abs/2403.09582, Remark 3.16).

**Test cases.**

- Hill's central extensions `E` of finite-index subgroups `U` of `SL_d(Z)`, `d >= 3`, by `Z/n`, `n >= 2`, such that every finite-index subgroup of `E` contains `Z/n` (`hill-arithmetic-groups-have-persistent-extensions`). For `d >= 6` they are not sofic (`hill-extensions-over-sl6z-are-nonsofic`, with Thom). Whether they are hyperlinear is not known to us. All central extensions of `SL_d(Z)` itself are hyperlinear (Chakraborty and Flores, https://arxiv.org/abs/2609.40246), so only proper subgroups `U` can give one that is not.
- Deligne's extension `E_8` of `Sp(16,Z)` by `Z`. Thom, https://arxiv.org/abs/2612.24298, p. 11, reports that Alon Dogon has proved flexible Hilbert-Schmidt stability of `Sp(16,Z)` and that `E_8` is not hyperlinear; the paper is in preparation and we have not seen it. With Theorem 1.3 of Dogon and Vigdorovich, https://arxiv.org/abs/2506.20843, it follows that `E_8/NZ` is not hyperlinear for some `N`, since `Sp(16,Z)` and `E_8` have property (T) (`hs-stability-forces-nonhyperlinear-central-extension`). Here `N >= 3`, since `E_8/2Z` is residually finite (same page of Thom). For this `E` the equation has no solution on an action that is weakly contained in finite actions.

**What does not follow.** For no `E` that is not hyperlinear, with `U` left-right sofic, do we know whether item 2 holds. Nonsoficity of `E` alone does not exclude a solution: Burton and Juschenko, https://arxiv.org/abs/2612.02968, give a hyperlinear group that is not sofic, and hyperlinear groups are left-right sofic (`hyperlinear-groups-are-left-right-sofic`). In the finite models of `F x F'`, words from the kernel of `F -> E` may move most points, even when they act trivially on `X`.

**Credit.** The mechanism is that of Gohla and Thom, https://arxiv.org/abs/2403.09582, Theorem 3.4 and the remark after it: the class of a finite central extension vanishes on the quotient of a free action of the extension. They use it for soficity of the extension. Items 4 to 6 are the argument of `gaussian-left-right-action-finite-iff-ce`, applied to a character of `Z`; the main tool is Kirchberg's theorem on amenable traces. That hyperlinearity of a central extension can be tested on one twisted group algebra for each character of the kernel is known; see the introduction of https://arxiv.org/abs/2609.40246, which refers to Thom, https://arxiv.org/abs/0810.2180. A limited search did not find the left-right statement in print.
