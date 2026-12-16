VERDICT: correct
REVIEWER: ga-cite-exist-ref-24
PROVER: ga-cite-exist

**What was checked.** Every line of the present text, by hand, against (KWF1)-(KWF5), the statement on projections, and the two items of the dichotomy in the target.

* *Strict compressor.* If all `t` with `tΓt^(-1) <= Γ` gave equality, they would normalize `Γ`, and they generate `G`. So a strict one exists.
* *Defect.* `a_Γ` commutes with `σ(Γ)` because `γΓ = Γ`. The cosets `γtΓ` and `tΓ` are equal exactly when `γ` is in `tΓt^(-1)`. Distinct cosets have distinct lamps. So `σ(t)a_Γσ(t)^*` is not in `σ(Γ)' ∩ N`.
* *Size.* `a_x` is a self-adjoint unitary and `a_x a_y` is a group element different from 1. So the distance in the 2-norm is `√2`, and `1/√2` for the projections.
* *The trace-preserving embedding.* `|(z+1)/2| = 1` with `|z| <= 1` only for `z = 1`, and a unitary of trace 1 is 1. So for an injective `π` the trace of `π(w) ⊕ 1` has absolute value less than 1 at each `w ≠ 1`, and its powers tend to 0. For a fixed exponent the tensor power is well defined on the ultraproduct. As `W` is countable, a diagonal sequence gives a homomorphism with the canonical trace, and this extends to `L(W)`. Right.
* *Dichotomy.* `Θ` keeps the distance `√2`, and `Θ∘σ` has trace 0 at every `g ≠ 1`. The second item is the contrapositive of the first.

**Is it complete in itself?** Yes, for countable `G`. The text now says that it assumes this for the dichotomy. This covers the pair of Kun and Thom, which is the source that the target means there; the other parts hold for every `G`.

**Changed after my first reading.** The dichotomy now assumes openly that `G` is countable and proves that a hyperlinear `W` has a trace-preserving embedding, and the introduction names this standard fact on models.

**Correction needed.** None in the route. The page of the target should say "countable" in its dichotomy too: with ultrafilters on the natural numbers its second item fails for very large `G`, which have no trace-faithful model at all.

**About the page of the target, not the route.** The discussion after the dichotomy is not proved by this route, and need not be. The sentence "refuting it produces a hyperlinear nonsofic wreath product" does not follow from the dichotomy: a model of `G` with a commutant that is not normalized need not extend to `W`. "The global route remains OPEN" is out of date for the pairs of Theorem E of Kun and Thom.

**Weakest point.** The dichotomy is proved for countable `G` only, while the target does not state this restriction.
