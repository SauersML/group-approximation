---
rg: 2
id: gaussian-left-right-action-finite-iff-ce
kind: claim
title: The Gaussian left-right action of a finite von Neumann algebra is approximated by finite actions exactly when the algebra is Connes embeddable
distinct_from:
  hyperlinear-groups-are-left-right-sofic: that is about the left-right action of a group on itself as a set; this is about every tracial von Neumann algebra, and for a group von Neumann algebra it gives the main part of that theorem back through the shift with Gaussian base.
  f2xf2-lacks-kechris-property-md: that is the existence of an action that finite actions do not approximate; this says which Gaussian actions finite actions do approximate.
  f2xf2-crossed-products-are-connes-embeddable: that asks for embeddability of crossed products of all actions; this ties embeddability of an algebra to approximation of one action by finite ones.
---

Let `F` and `F'` be countable free groups and `G = F x F'`. The Gaussian action `Gauss(pi)` of an orthogonal representation `pi` of `G` is the p.m.p. action on the Gaussian process `(x(xi))` indexed by the vectors `xi` of `pi`, with covariance the inner product. A unitary representation is regarded as an orthogonal one through the real part of the inner product. "Weakly contained in finite actions" is in the sense of Kechris, for the family of all actions of `G` on finite sets with the uniform measure; such actions are sofic. A representation `pi` is weakly contained in finite-dimensional representations if every finite matrix of its coefficients, on every finite set of group elements, is a limit of such matrices for finite-dimensional unitary representations; for orthogonal `pi` this refers to the complexification. All representations are separable.

**Theorem 1.** `Gauss(pi)` is weakly contained in finite actions if and only if `pi` is weakly contained in finite-dimensional representations of `G`.

**Theorem 2.** Let `F' = F`, let `M` be a von Neumann algebra with separable predual and a faithful normal tracial state `tau`, and let `phi: F -> U(M)` be a homomorphism with `phi(F)'' = M`. Let `G = F x F` act on `L^2(M)` by `pi(u,v) y = phi(u) y phi(v)^*`. The following are equivalent.

1. `M` embeds into an ultrapower of the hyperfinite II_1 factor, preserving the trace.
2. `pi` is weakly contained in finite-dimensional representations.
3. `Gauss(pi)` is weakly contained in finite actions.

So if `M` is Connes embeddable, then `Gauss(pi)` is sofic.

**Consequences.**

- *Groups.* For `M = L(Q)` and `phi` given by an epimorphism `F -> Q`, `Gauss(pi)` is the shift of `F x F` over the set `Q`, with Gaussian base and the left-right action on `Q`. So for hyperlinear `Q` this shift is sofic. By `sofic-bernoulli-shift-forces-sofic-set-action` the left-right action of `F x F` on `Q` is then sofic, which is the main part of `hyperlinear-groups-are-left-right-sofic`. For every countable `Q` this shift is sofic if and only if `Q` is left-right sofic.
- *A named test case.* By the negative solution of the Connes embedding problem (Ji, Natarajan, Vidick, Wright and Yuen, https://arxiv.org/abs/2001.04383) there is a separable II_1 factor without property 1, and one can take such an `M` with a `phi` as above for `F = F_2`. If `Gauss(pi)` is not sofic, then `F_2 x F_2` has a nonsofic action. If it is sofic, then `F_2 x F_2`, which is residually finite, is not stable in finite actions; Gohla and Thom, https://arxiv.org/abs/2403.09582, Question 3.12, ask for such a group, and Remark 3.16 there names `F_2 x F_2`. Pinke, https://arxiv.org/abs/2610.35841, has since given another group of this kind.

**What does not follow.** For `M` that is not Connes embeddable we do not know whether `Gauss(pi)` is sofic. The theorem excludes only models that are actions of `F x F`; soficity allows maps that are almost multiplicative.

**Credit.** This is a short synthesis. The equivalence of 1 and 2 is in substance Kirchberg's theorem; for groups it is stated in the introduction of Alekseev and Thom, https://arxiv.org/abs/2512.14147. That weak containment of representations passes to their Gaussian actions is Lemma 7.2 of Bowen and Tucker-Drob, https://arxiv.org/abs/1105.0648, who refer to Kechris. The other direction of Theorem 1 is the standard argument, due to Kechris, that property MD implies property FD. The artifact of `f2xf2-lacks-kechris-property-md` recalls it, uses a Gaussian action as a witness against stability in finite actions, and lets the two free groups act on separate coordinates of a compact group; `hyperlinear-groups-are-left-right-sofic` uses the same splitting for matrices. A limited search did not find the two theorems in print.
