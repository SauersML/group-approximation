import GroupApproximation.Ising.Torus.HasPlusPhase
import GroupApproximation.Ising.Torus.Main

/-!
# The torus at low temperature, started from all plus or from all minus

`randomStart`: for each `d ≥ 2` there are `b₁` and an exponent `c` such that for each `b ≥ b₁` the
Glauber dynamics on `(ℤ/n)^d`, started from all plus or from all minus with probability `1 / 2`
each, is within `ε` of its equilibrium at all times `t ≥ (n / ε) ^ c`, for all large `n` and each
`ε` between `exp (-a * n)` and `1`, where `a > 0` may depend on `b`.

The plus phase comes from the contours (`hasPlusPhase`), and the bound for the time from the box
with plus outside (`randomStart_of_hasPlusPhase`).
-/

set_option autoImplicit false

namespace ColdIsing.Torus

/-- **The theorem on the torus.** -/
theorem randomStart {d : ℕ} (hd : 2 ≤ d) : RandomStart d :=
  randomStart_of_hasPlusPhase hd (hasPlusPhase hd)

end ColdIsing.Torus
