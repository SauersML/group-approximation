import GroupApproximation.Taut.Cayley.Mean
import GroupApproximation.Taut.Det.Image
import GroupApproximation.Taut.Det.Main

set_option autoImplicit false

/-!
# The inequality of the determinants for the Cayley plane

The map `T` of the Cayley plane preserves positivity, the trace and the identity. So the general
inequality for such maps applies, with `N = 16` and `δ = 8`.
-/

namespace GroupApproximation.Taut.Cayley

open Matrix

/-- `det (T H) ≥ det H` for the Cayley plane. -/
theorem cayleyDeterminant : CayleyDeterminant := fun S hS H hH =>
  Det.detOfImage (Fin 16) (cayleyMap S) H
    (hS.bistochastic (Fintype.card_fin 9) (Fintype.card_fin 16)) hH

/-- The inequality for the Cayley plane, with its case of equality. -/
theorem cayleyInequality : CayleyInequality := by
  intro S hS H hH ht
  have h := Det.detInequality (Fin 16) (cayleyMap S) 8 H
    (hS.bistochastic (Fintype.card_fin 9) (Fintype.card_fin 16)) (by norm_num)
    (by rw [Fintype.card_fin]; norm_num) hH ht
  have h7 : Det.meanHess 8 (cayleyMap S) H = (1 - H) + (7 : ℝ) • cayleyMap S H := by
    rw [Det.meanHess]
    norm_num
  have h22 : (16 : ℝ) + 8 - 2 = 22 := by norm_num
  rw [h7, Fintype.card_fin, Nat.cast_ofNat, h22] at h
  exact h

/-- The inequality for the means over a probability measure on the unit vectors. -/
theorem cayleyMeanInequality : CayleyMeanInequality := by
  intro S hS μ hμ hu H K hH hK
  haveI := hμ
  rw [mean_hessian S hu hH hK]
  exact cayleyInequality S hS H (posSemidef_mean hu hH) (trace_mean hu hH)

end GroupApproximation.Taut.Cayley
