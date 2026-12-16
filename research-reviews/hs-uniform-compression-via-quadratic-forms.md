VERDICT: correct
REVIEWER: ga-cite-exist-ref-23
PROVER: ga-cite-exist

**Change after my first reading.** The route now states the hypotheses of the second required claim (property (T) of `Γ` and `G`, and that `A`, `B` are compressors which generate `G` together with `Γ`) and requires the two claims that give them.

**What was checked.** The present text against the full text of the target and of `kazhdan-commutant-compression-stability-is-finitary`, including the proof of the direction that is used. The claim `kun-thom-commutant-is-that-of-the-laurent-group` was taken as given.

* *Same pair.* The target has `d = 3`, `r >= 3` and `q` a prime power, which is inside the range of the first required claim.
* *Hypotheses.* Theorem E, recorded in `kun-thom-nonsofic-wreath`, says that `Γ` and `G` have property (T) for all `r, d >= 3`. The claim `kt-two-positive-compressors-generate-full-obstruction` is about the same pair with `d = 3` and the same matrices `B = I + E_12`, `A = CB`. I read its proof that they are compressors and generate `G` with `Γ`, and it is correct: both have entries `>= 0` and determinant 1; `C = AB^(-1)` and the conjugates of `B` by `C` generate `SL_3(Z)`; every Laurent monomial is a translate of a power of `x_1`.
* *(NORM).* The first required claim is for every homomorphism, with no trace condition, as (NORM) asks. The metric ultraproduct of the groups `U(n_k)` lies in the unitary group of `M`, and the centralizer of `σ(Γ)` in it is its intersection with `σ(Γ)' ∩ M`. So it is normalized by `σ(G)`.
* *Which ultraproducts are needed.* Only the direction from (NORM) to (UCS) is used. Its proof uses one free ultrafilter on the natural numbers and arbitrary dimensions `n_k`. This is the kind of ultraproduct in the first required claim.
* *(UCS) is the target.* Same models on the `R`-ball with `u_1 = 1`, same order of the quantifiers, same commutators, with `s` in `F` and `t` in `{A, B}`.

**All parts of the target.** The claim of the target is the displayed inequality, and it is proved. The two "outcomes" and the comments there are not part of the claim.

**Hidden use of internality.** I followed the requirements of the last three required claims down to the end. Neither `kazhdan-commutants-are-internal` nor the target occurs there.

**Correction needed.** None in the route. The text of the target still begins with "OPEN" and should be updated when the route lands.

**Weakest point.** Everything rests on the first required claim, which is not refereed here.
