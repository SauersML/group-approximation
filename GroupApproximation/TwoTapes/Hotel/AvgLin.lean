import GroupApproximation.TwoTapes.Model

/-!
# Averages of conjugations, as linear maps of matrices

`avgLin φ a` is the linear map of matrices that belongs to the element `a` of the group algebra: a group element
`g` acts by `v ↦ φ g * v * (φ g)ᴴ`.  A list is moved entry by entry (`act_eq`).
-/

open Matrix
open scoped Matrix ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {G : Type} [Group G]

theorem rsmul_coe {d : ℕ} (c : ℝ) (x : Mat d) : c • x = (c : ℂ) • x := by ext; simp

/-- An element of the group algebra, as a linear map of matrices. -/
def avgLin {d : ℕ} (φ : G → UMat d) (a : MonoidAlgebra ℝ G) : Mat d →ₗ[ℂ] Mat d :=
  ∑ g ∈ a.coeff.support, ((a.coeff g : ℝ) : ℂ) • conjLin (φ g)

theorem act_eq {d : ℕ} (φ : G → UMat d) {ι : Type} [Fintype ι] (Z : ι → Mat d) (a : MonoidAlgebra ℝ G) :
    act φ Z a = fun j => avgLin φ a (Z j) := by
  funext j
  rw [act_apply, avgLin, Finset.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Pi.smul_apply, LinearMap.smul_apply, rsmul_coe]
  rfl

theorem avgLin_star {d : ℕ} (φ : G → UMat d) (a : MonoidAlgebra ℝ G) (m : Mat d) :
    (avgLin φ a m)ᴴ = avgLin φ a mᴴ := by
  rw [avgLin, LinearMap.sum_apply, LinearMap.sum_apply, conjTranspose_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  show ((φ g : Mat d) * m * (φ g : Mat d)ᴴ)ᴴ = (φ g : Mat d) * mᴴ * (φ g : Mat d)ᴴ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem avgLin_rsmul {d : ℕ} (φ : G → UMat d) (a : MonoidAlgebra ℝ G) (c : ℝ) (m : Mat d) :
    avgLin φ a (c • m) = c • avgLin φ a m := by
  rw [rsmul_coe c m, map_smul, rsmul_coe c (avgLin φ a m)]

theorem conjLin_rsmul {d : ℕ} (u : UMat d) (c : ℝ) (m : Mat d) : conjLin u (c • m) = c • conjLin u m := by
  rw [rsmul_coe c m, map_smul, rsmul_coe c (conjLin u m)]

end

end GroupApproximation.TwoTapes.Hotel
