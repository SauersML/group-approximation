VERDICT: correct
REVIEWER: ga-cite-exist-ref-23
PROVER: ga-cite-exist

**What was checked.** Every step, against the full text of the target and of the required claim on fibre parity. The claim `kun-thom-commutant-is-that-of-the-laurent-group` was taken as given.

* The normal closure of `Γ` in `G` is `EL_r(R)`: this is stated in the required claim on fibre parity, for the same range `r, d >= 3`, and its proof there (Steinberg relations, `r >= 3`) is correct.
* `a_K` commutes with `K`, so with `Γ`. The required claim, applied to the restriction of `ρ` to `G`, gives that `ρ(a_K)` commutes with `ρ(N)`. Nothing about `K` is used except `Γ <= K`; so `K` need not have property (T) or be infranormal, as the target says.
* Conjugation by `g` and normality of `N` give `ρ(a_(nx)) = ρ(a_x)` for all `x` in `G/K`. Lamps have order 2, so all pairs `a_(nx)a_x` are killed.
* For a homomorphism to a hyperlinear group: `W_K` is countable, so the image is a countable hyperlinear group, and it embeds in the unitary group of a tracial matrix ultraproduct. So the same pairs are killed.
* If `n` is in `N` and not in `K`, then `nK ≠ K` and the pair is not 1. So `W_K` is not hyperlinear.

**All parts of the target.** Proved: non-hyperlinearity, the collapse of every lamp pair in every hyperlinear target, and the existence of a nontrivial pair. The remark of the target that the threshold is attained at `K = N` is part 2 of the required claim on fibre parity.

**Hidden use of internality.** I followed the requirements of the claim on fibre parity down to the end. `kazhdan-commutants-are-internal` does not occur there, and neither does the target. So there is no circle, and the first sentence of the route is right.

**Correction needed.** None. Optional: add the word "countable" where the image is embedded.

**Weakest point.** Everything rests on the first required claim, which is not refereed here.
