---
rg: 2
id: central-extension-left-right-sofic-iff-char-splits
kind: claim
title: A finite central extension of a left-right sofic group is left-right sofic exactly when one character of a fibre product of free groups becomes a coboundary on a sofic action
distinct_from:
  every-countable-group-is-left-right-sofic: that is the open statement for all groups; this gives an exact test for finite central extensions, among them, given Thom's preprint, nonsofic ones.
  op-finite-extension-sofic-iff-section-action-sofic: that is the one-sided version, for soficity of the group itself; this is two-sided and concerns left-right soficity.
  stable-finite-actions-extension-sofic-iff-class-norm-vanishes: that concerns soficity of an extension of a group that is stable in finite actions; this concerns left-right soficity, with no stability assumption.
  mikhailova-left-right-soficity-is-one-color-code: that is a criterion for every group in terms of colorings; this uses the central extension to reduce it to one equation with values in a finite group.
---

Let `1 -> Z -> E -> U -> 1` be a central extension of countable groups with `Z` finite, and `U` left-right sofic, for example residually finite (Gao, https://arxiv.org/abs/2402.17150, last section). Let `q: F -> E` and `q': F' -> E` be epimorphisms from countable free groups, `G = F x F'`, and

`P = {(u,u') in G : q(u) Z = q'(u') Z}`, `chi: P -> Z`, `chi(u,u') = q(u) q'(u')^(-1)`.

**Statement.** `chi` is a homomorphism, and the following are equivalent.

1. The left-right action of `G` on `E`, `(u,u').e = q(u) e q'(u')^(-1)`, is sofic.
2. There are a sofic p.m.p. action of `G` on some `(X,mu)` and a measurable `h: X -> Z` with `h(px) = chi(p) h(x)` for every `p` in `P` and almost every `x`.
3. The action of `G` co-induced from the action of `P` on `Z` by translation through `chi` is sofic.

Item 1 does not depend on the choice of `q` and `q'`: lift one free cover to another and pull back. So it says that `E` is left-right sofic.

**Why it matters for `F_2 x F_2`.** If `E` is not left-right sofic, then `F_2 x F_2` has a nonsofic action, and item 3 names one. Test cases are the central extensions `E` of finite-index subgroups `U` of `SL_d(Z)`, `d >= 3`, by `Z/n`, `n >= 2`, in which every finite-index subgroup contains `Z/n` (Hill, see `hill-arithmetic-groups-have-persistent-extensions`). For `d >= 6` these are not sofic, given Section 2 of Thom's preprint (`hill-extensions-over-sl6z-are-nonsofic`). The action in item 3 factors through `E x E`, which has property (T) for these `E`; but its soficity is asked for as an action of `F x F'`.

**What does not follow.** It is not decided for any such `E` whether item 2 holds. If `E` is hyperlinear, then it does, because every hyperlinear group is left-right sofic (`hyperlinear-groups-are-left-right-sofic`). So a negative answer for one such `E` needs an `E` that is not hyperlinear, and we do not know whether these `E` are hyperlinear. Nonsoficity alone is not enough: Burton and Juschenko, https://arxiv.org/abs/2612.02968 (a preprint), give a hyperlinear group that is not sofic, and it is left-right sofic by the same theorem. In the finite models of `F x F'`, words from the kernel of `F -> E` may move most points, even when they act trivially on `X`.

**Credit.** The mechanism is that of Gohla and Thom, https://arxiv.org/abs/2403.09582, Theorem 3.4 and the remark after it: the class of a finite central extension vanishes on the quotient of a free action of the extension. They use it for soficity of the extension. A limited search did not find the left-right statement in print.
