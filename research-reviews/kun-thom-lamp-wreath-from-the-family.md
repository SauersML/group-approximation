VERDICT: correct
REVIEWER: ga-cite-exist-ref-23
PROVER: ga-cite-exist

**Change after my first reading.** My first verdict was "gap", because the named element and the finite obstruction of the target were not proved; the route now has a paragraph for each of them and also requires `kun-thom-commutant-is-that-of-the-laurent-group`.

**What was checked.** The present text, step by step, against the full text of the target. The claim `kun-thom-commutant-is-that-of-the-laurent-group` was taken as given.

* *Not hyperlinear.* The group of the target is `W_(2,3,3)`, and the first required claim covers it.
* *The named element.* The base lamp commutes with `Γ`, so its image commutes with `ρ(N)`; the second required claim has no trace condition, so it applies to `ρ` on `G`. Conjugating by `t`, the image of the lamp at `tΓ` commutes with `ρ(tNt^(-1)) = ρ(N)`. `gamma_0` is in `N`, and it moves the lamp at `tΓ` to the lamp at `gamma_0 tΓ`. So the two images are equal, and as lamps have order 2, `ρ(b) = I`. This holds for every nonprincipal ultrafilter on the natural numbers and all dimensions, as the target asks.
* *`b` is not 1.* `t` is `I + E_12` and sends `x_2` to `x_1x_2`, so the entries of `tΓt^(-1)` lie in `F_2[x_1, x_1x_2, x_3]`. There every monomial has an exponent of `x_1` at least that of `x_2`, so `x_2` is not in it. So `gamma_0` is not in `tΓt^(-1)`, and the two cosets differ.
* *The finite obstruction.* The negation is formed correctly: if `F_k, 1/k` does not work, there is one `φ_k` for which both (i) and (ii) fail, so all defects and all deviations are below `1/k`. For fixed `g, h` the elements `g, h, gh` lie in `F_k` for all large `k`, so `ρ` is a homomorphism. The dimensions `d_k` need not grow. As `b ≠ e`, the norm of `ρ(b) - I` is the limit `√2`. This contradicts `ρ(b) = I`. So one pair `F, η` serves all dimensions.

**All parts of the target.** `W` is countable, `b ≠ e`, `ρ(b) = I` for every `ρ`, the existence of `F` and `η`, and non-hyperlinearity: all are proved.

**On the first sentence of the route.** On main the first required claim has an older route that does use `kazhdan-commutants-are-internal`. The sentence is true through the new route `kun-thom-wreath-family-via-quadratic-forms`. There is no circle.

**Correction needed.** None. Optional: the first required claim can be dropped, since `ρ(b) = I` and `b ≠ 1` already show that no `ρ` is injective, and `W` is countable; then the first sentence is true without any comment. Also `N` is notation of the second required claim, not of the target.

**Weakest point.** Everything rests on `kun-thom-commutant-is-that-of-the-laurent-group`, which is not refereed here.
