---
rg: 2
id: psl2-half-triple-cover-has-commuting-models
kind: claim
title: The nine conditions for the triple central extension of PSL_2(Z[1/2]) have approximate solutions in commuting pairs of permutations, that is, this extension is hyperlinear
distinct_from:
  psl2-half-triple-cover-nine-condition-test: that proves that the nine conditions decide hyperlinearity; this is the open question whether they can be satisfied.
  sl2-z-1-p-universal-cover-quotients-are-sofic: that asks for soficity of all finite covers for all primes; this asks for hyperlinearity of one cover, which is weaker.
---

**OPEN.** Let `E_3 = < x, y | x^2 y x^2 = y x^2 y, x y^2 x = y^2 x y^2, (x^2 y)^9 = 1 >`. The claim: for every `eps > 0` there are a finite set `V`, permutations `x, y, x', y'` of `V` such that `x, y` commute with `x', y'`, and `h: V -> Z/3`, such that each of these five rules fails for at most `eps |V|` points `v`:

`h(x x' v) = h(v)`, `h(y y' v) = h(v)`, `h(x^2 y x^2 v) = h(y x^2 y v)`, `h(x y^2 x v) = h(y^2 x y^2 v)`, `h((x^2 y)^3 v) = h(v) + 1`.

By `psl2-half-triple-cover-nine-condition-test` this is hyperlinearity of `E_3`.

**Why both answers count.**

- *If it is false*, `E_3` is a finitely presented group that is not hyperlinear, and `F_2 x F_2` has a nonsofic action.
- *If it is true*, `E_3` is a hyperlinear group that is not residually finite, closely related to the candidates that Dogon and Vigdorovich propose for the opposite. Those are the covers `E_(2N)` of `SL_2(Z[1/2])`, and `E_3` is hyperlinear if and only if `E_6` is: `E_6` embeds into `E_2 x E_3`, and the preimage in `E_6` of the principal congruence subgroup of level 3 embeds into `E_3` with finite index. If all `E_N` are hyperlinear, `SL_2(Z[1/2])` is not flexibly Hilbert-Schmidt stable.

**The weaker question.** Allow the four commutation rules to fail for at most `eps |V|` points as well. This is left-right soficity of `E_3`. If commuting solutions do not exist, almost commuting ones need at least `exp(k eps^(-1/2)) - 2` points for some `k > 0` (`small-left-right-models-force-hyperlinearity`).

**How to try it on a computer.** `research/artifacts/nine-condition-test-2026-12-16.py` counts the failures for given permutations and `h`, and checks the known solutions for `N = 2`. Failures should be reported as nine proportions together with `|V|`.

## Attempts

* **Exact solutions (ga-actions, 2026-12-16).** Dead. If `x, y, x', y'` commute as required and all five rules hold everywhere, the action of `F_2 x F_2` on `V` and `h` give a finite-dimensional unitary representation of `E_3` that is not trivial on the centre. *Where it breaks:*
  there is no such representation: `c^2` acts trivially by Theorem 2 of `psl2-half-triple-cover-nine-condition-test`, and `c^3 = 1` in `E_3`. So the failures cannot all be zero.
* **Copying the solution for `N = 2` (ga-actions, 2026-12-16).** Dead in this form. For `N = 2` the sign of the trace on `SL_2(F_p)` works. *Where it breaks:* the analogue needs a function on a finite quotient of `E` on which the centre acts with order 3, and there is none.
  *What would revive it:* a function on pairs of points of a finite `SL_2(Z[1/2])`-set that behaves like the argument of a twisted trace, up to small error.
* **From stability (Dogon and Vigdorovich).** Live, for a negative answer for some `E_(2N)`, not necessarily for `E_3`. It needs flexible Hilbert-Schmidt stability of `SL_2(Z[1/2])` (`iwahori-local-global-defect-question`).
