VERDICT: correct
REVIEWER: ga-cite-exist-ref-23
PROVER: ga-cite-exist

**What was checked.** Every step, against the full text of the target. The claim `kun-thom-commutant-is-that-of-the-laurent-group` was taken as given.

* `Γ` fixes the coset `Γ`, so the lamp there commutes with `Γ` in the wreath product. The required claim is for all homomorphisms from `G` to the unitary group of `M`, with no condition on the trace, so it applies to the restriction of `ρ` to `G`. It gives that `ρ(a_Γ)` commutes with `ρ(N)`.
* Conjugating `ρ(a_(nΓ)) = ρ(a_Γ)` by `g` gives the cosets `gnΓ = (gng^(-1))gΓ` and `gΓ`. As `N` is normal, `gng^(-1)` runs through all of `N`. Correct.
* `t` is the matrix `I + E_12`, of determinant 1. The entries of matrices in `tΓt^(-1)` lie in the span of monomials whose exponent of `x_1` is at least that of `x_2`. So `e_12(x_2)` is not among them, `t` is a strict compressor, and `γtΓ ≠ tΓ`, since equality would mean `γ` in `tΓt^(-1)`. So `b ≠ 1`.
* `γ` is in `N`, so the two lamps have the same image; they have order 2, so `ρ(b) = 1`.
* The group is countable. A countable hyperlinear group embeds in the unitary group of a tracial matrix ultraproduct. So the group is not hyperlinear.

**All parts of the target.** Both are proved, for every prime power `q` and all `r, d >= 3`: the group is not hyperlinear, and there are `t` and `γ` with `b ≠ 1` killed by every homomorphism.

**Correction needed.** None. Optional: say that "tracial matrix ultraproduct" means one over a nonprincipal ultrafilter on the natural numbers, as in the required claim.

**Weakest point.** Everything rests on the required claim, which is not refereed here.
