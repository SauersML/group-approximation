---
rg: 2
id: actions-bernoulli-on-one-factor-are-sofic
kind: claim
title: An action of the product of a free group and a sofic group that is a finite-base Bernoulli shift for the sofic factor is sofic, and it is weakly contained in finite actions if that factor is residually finite
distinct_from:
  nonsofic-f-x-f-actions-have-lipschitz-certificates: that is a criterion for nonsoficity in models of one free factor; this proves soficity for a class of actions.
  gaussian-left-right-action-finite-iff-ce: that treats Gaussian actions through representations; this treats all actions that commute with a Bernoulli shift, with no linear structure.
  paunescu-class-closed-under-amenable-extensions: that is about groups all of whose actions are sofic; this is about one class of actions of groups such as `F_2 x F_2`, for which this is open.
---

**Theorem.** Let `Lambda` be a countable sofic group, `F` a countable free group, `Y` a finite set with a probability measure `nu`, and let `Lambda` act on `X = Y^Lambda` with the product measure by `(l y)(x) = y(l^(-1)x)`. Let `F` act on `X` by measure preserving maps that commute with `Lambda`. Then the action of `F x Lambda` on `X`, and each of its factors, is sofic. If `Lambda` is residually finite, it is weakly contained in finite actions.

**For `F_2 x F_2`.** A nonsofic action of `F x F'` is not a factor of an action whose restriction to one of the two free groups is a Bernoulli shift with finite base. By `gaussian-left-right-action-finite-iff-ce`, the same holds for the Gaussian action of a tracial von Neumann algebra that is not Connes embeddable, whether or not it is sofic.

**What the proof uses.** The maps of `F` are corrected to measure preserving bijections of the space of all colourings of a finite model of `Lambda`, times an interval. They commute exactly with the permutations that model `Lambda`, which move only the points of the model. The correction exists because an invertible code loses almost no entropy, and by Marton's inequality a distribution with almost the right one-point marginals and almost full entropy is close to the product measure in the mean Hamming distance.

**What does not follow.** Nothing is said about bases of infinite entropy, or about actions that are Bernoulli only relative to a factor.

**Credit.** The tools are standard: block codes on sofic models as in Bowen's sofic entropy, and Marton's transport inequality. A limited search did not find the statement in print.
