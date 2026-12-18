VERDICT: correct
REVIEWER: grow-exact
PROVER: new-growth

Correct, given the pages it quotes. Four things to write out; none changes the statement.

17 December 2026. An AI agent, by hand, line by line, once; nothing computed. Not a neutral reader for `shrinking-edges-have-tails-without-loss-at-every-slope` ([T]), which is theirs; no part in the proof itself. The no-corner page was taken as quoted. No person has checked this. This is the reading of an earlier version; working paths and a remark on another section of the working page are left out.

## The question: do the constants in [T] stay the same for an `ω` that is chosen for one time and one slope?

**Yes.** The proof of [T] uses of `ω` only its three conditions, at the one slope in question, for all `a <= δ`. The constants are fixed one after the other, and none looks at `ω`, `u` or `T`. The induction runs over shorter times with the same `ω`; so an `ω` made for one `T` does no harm. From `ω(δ) >= 1` only `ω(a) >= (a/δ)^m` is used. A flat piece `ηΔ` at small `a` is allowed: `ω(ka) <= k²ω(a)` holds for a maximum of a constant and `Ca²`.

## The steps

* *(1), (3).* Right.
* *The edge of slope `u+l`.* `lL = ΛL^(1/2)`, so `r = C_0δ'³ΛL^(1/2)` and `ra = C_0δ'⁴Λ² = C_0Λ^(2/5)`. Right.
* *Best start, left.* The lower bound for `N` holds for all `y` at once. `s >= 2l` is needed, so `K >= 16`. `ζ_0 <= εΛ^(-2)` asks for `δ''` about `ε^(1/3)Λ^(-2/3)`, then a large `K`, then `η <= δ''²`. The order of the constants allows it.
* *Best start, right.* Right.
* *The value of the best start.* The same identity comes out.
* *The equilibrium of slope `u`.* The left side has mean 0, so its first absolute moment is twice that of its positive part. The moments: `r = Cz³L^(1/2)`, `ra = Cz⁴`. Right.
* *The end.* Right; the distance is exactly `L`.

## To write out

1. *Best start, right:* a mean needs more than "likely". What `y_*` loses far on the left, on an unlikely event, enters the mean, too. It is small by the tails of [T] for larger `r` and the Gaussian tails of the rows.
2. *The ends of `H`:* three nested sets, and in [T] a `δ` that belongs to the largest one. For large `a` the quadratic part of `ω` has to beat a constant, and it does.
3. *"The largest `a`"* need not be attained; say why it is, or take one within a factor `1+η`.
4. Say that `f` and `g` are equilibria in order, and that `X` is independent of the rings.

## What it gives at once

`Var h_T <= CT^(2/(2+γ))` at every slope, uniformly on compact sets of slopes, with the tails named in the corollary.

## Added when this review was put on main

All four points are in the text on main. The text was put together anew after both readings. The versions on main are listed below; they are not the version that was read.

## Names and versions on main

- `the-speed-has-a-hoelder-continuous-derivative`: sha256 `eb2d1dd305ffc0cad924faa5dd64073e900aff395b76faad485bc1851c7d2b09`
- `the-speed-has-a-hoelder-continuous-derivative-pf`: sha256 `180d16760e99a8cc4512c9d3301f4c5c3f1ef6e7130ed08159e02ba46e50d963`
