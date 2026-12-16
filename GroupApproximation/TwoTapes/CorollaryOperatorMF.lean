import GroupApproximation.TwoTapes.Corollaries
import GroupApproximation.Sofic.OperatorMF

/-!
# No imitation excludes the MF property of `Sofic/OperatorMF.lean`

`IsOperatorMF` embeds the group into unitary sequences modulo operator-norm null unitary sequences.
That quotient maps injectively to the unitary group of bounded families modulo null families.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u

/-- A unitary sequence as a unitary of the quotient. -/
def unitarySequenceHom (X : ℕ → FiniteModel) :
    (∀ k, Matrix.unitaryGroup (X k) ℂ) →*
      unitary (opNull (fun k ↦ (X k).carrier) (cofinite : Filter ℕ)).Quot :=
  StarIdeal.homOfMulMod _ (fun v ↦ unitaryFamily v) (fun _ ↦ star_unitaryFamily_mul _)
    (fun _ ↦ unitaryFamily_mul_star _) fun v w ↦ by
      have h : unitaryFamily (v * w) - unitaryFamily v * unitaryFamily w = 0 :=
        sub_eq_zero.mpr (bounded_ext fun _ ↦ rfl)
      rw [h]
      exact Submodule.zero_mem _

theorem unitarySequenceHom_eq_one_iff (X : ℕ → FiniteModel)
    (v : ∀ k, Matrix.unitaryGroup (X k) ℂ) :
    unitarySequenceHom X v = 1 ↔ v ∈ nullCofiniteOpSubgroup X := by
  have h1 : unitarySequenceHom X v = 1 ↔
      Tendsto (fun k ↦ ‖(v k : Matrix (X k) (X k) ℂ) - 1‖) cofinite (𝓝 0) := by
    rw [Subtype.ext_iff]
    show (opNull (fun k ↦ (X k).carrier) (cofinite : Filter ℕ)).proj (unitaryFamily v) = 1 ↔ _
    rw [← map_one (opNull (fun k ↦ (X k).carrier) (cofinite : Filter ℕ)).proj,
      StarIdeal.proj_eq_iff]
    have e : ∀ k, ‖(unitaryFamily v - 1 : BoundedFamilies fun k ↦ (X k).carrier).1 k‖ =
        ‖(v k : Matrix (X k) (X k) ℂ) - 1‖ := by
      intro k
      show ‖coord k (unitaryFamily v - 1 : BoundedFamilies fun k ↦ (X k).carrier)‖ = _
      rw [map_sub, map_one]
      rfl
    rw [mem_opNull]
    exact tendsto_congr e
  rw [h1, tendsto_zero_iff_norm_tendsto_zero]
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk
    rwa [norm_norm] at hk
  · intro h
    refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun k ↦
      ha.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
    filter_upwards [h ε hε] with k hk
    rwa [norm_norm]

theorem not_isOperatorMF_of_noImitation {G : Type u} [Group G] [Nontrivial G]
    (h : NoImitation.{u, 0} G) : ¬ IsOperatorMF G := by
  rintro ⟨X, _, ρ, hρ⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let π : NormMatrixCoronaUnitary X →*
      unitary (opNull (fun k ↦ (X k).carrier) (cofinite : Filter ℕ)).Quot :=
    QuotientGroup.lift (nullCofiniteOpSubgroup X) (unitarySequenceHom X)
      fun v hv ↦ (unitarySequenceHom_eq_one_iff X v).mpr hv
  have h1 : π (ρ g) = 1 := by
    have h2 := h _ _ _ (π.comp ρ)
    exact DFunLike.congr_fun h2 g
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (ρ g)
  rw [← hv] at h1
  have h3 : v ∈ nullCofiniteOpSubgroup X := (unitarySequenceHom_eq_one_iff X v).mp h1
  have h4 : ρ g = 1 := by rw [← hv]; exact (QuotientGroup.eq_one_iff v).mpr h3
  exact hg (hρ (h4.trans (map_one ρ).symm))

end

end TwoTapes
end GroupApproximation
