VERDICT: correct
REVIEWER: ga-cite-exist-ref-23
PROVER: ga-cite-exist

**Change after my first reading.** The route now says why `K <= Rad_hyp(W)` follows from the statement about ultraproducts (`W` is countable, so its hyperlinear quotients embed), and it adds that finite groups embed in such unitary groups too.

**What was checked.** The present text, step by step, against the full text of the target and of the required claim on fibre parity. The claim `kun-thom-commutant-is-that-of-the-laurent-group` was taken as given.

* *`K` is killed by every `σ`.* The base lamp commutes with `Γ`, so its image commutes with `σ(N)`. After conjugation, any two lamps over one point of `G/N` have the same image. The cosets over `gN` are the `gnΓ` with `n` in `N`, so this covers whole fibres. An even configuration is a finite product of pairs in fibres, and lamps have order 2.
* *From ultraproducts to hyperlinear groups.* The image of a homomorphism from `W` to a hyperlinear group is a countable subgroup of it, so it is hyperlinear and a quotient of `W`, and it embeds in the unitary group of some such `M`. So the homomorphism kills `K`, and `K <= Rad_hyp(W)`. Correct.
* *The chain.* `Rad_hyp <= Rad_sof`, because sofic groups are hyperlinear. `Rad_sof <= Res_fin`, because finite groups are sofic. `Res_fin <= K`, because `W/K` is residually finite. With `K <= Rad_hyp` all four are equal. The directions of the inclusions are right.
* The form of the quotient, the quotient map and residual finiteness are part 2 of the required claim on fibre parity.

**All parts of the target.** The equalities, the quotient and the factorization are proved; the factorization is unique because `W -> W/K` is surjective. The target also says that `Rad_hyp(W)` is the intersection of the kernels of all homomorphisms to unitary groups of tracial matrix ultraproducts. The route has both halves of this: every `σ` kills `K`, and every finite quotient of `W/K` embeds in such a unitary group, so the intersection is contained in `Res_fin(W) = K`. It does not write the conclusion down.

**Hidden use of internality.** I followed the requirements of the claim on fibre parity down to the end. Neither `kazhdan-commutants-are-internal` nor the target occurs there.

**Correction needed.** None. Optional: after "all are equal" add "and equal to the intersection of the kernels of all `σ`".

**Weakest point.** Everything rests on the first required claim, which is not refereed here.
