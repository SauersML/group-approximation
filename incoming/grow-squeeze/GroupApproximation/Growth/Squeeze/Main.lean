import GroupApproximation.Growth.Squeeze.Limit
import GroupApproximation.Growth.Squeeze.Mass
import GroupApproximation.Growth.Squeeze.Moments
import GroupApproximation.Growth.Squeeze.ToLine

/-!
# The same limit for all rates

`sameLimit` proves `SameLimit`.  For `k = 0` the rescaled `J` is the mean of a function of the
rescaled heights that is within `T ^ (-1/3)` of `mass ψ`.  As `mass ψ` is Lipschitz, its mean
converges, and `tendsto_of_squeezedBelow` carries the limit over to all rates.  The theorem is
**relative to** `ExclusionLimit`, which is a hypothesis here.

`tendsto_of_rings` and `tendsto_size_of_rings` put this together with the passage from rings to the
line: they start from the local comparison and the two signs on rings.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace GroupApproximation.Growth.Squeeze

variable {ι : Type} [Fintype ι]

/-- The absolute value of one height is Lipschitz. -/
theorem lipschitz_abs_apply (i : ι) : LipschitzWith 1 fun x : ι → ℝ ↦ |x i| := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  have h1 := abs_apply_le (x - y) i
  rw [Pi.sub_apply, ← dist_eq_norm] at h1
  have h2 := abs_sub_abs_le_abs_sub (x i) (y i)
  linarith

/-- The rescaled mean of `latticeMass` has the limit that belongs to the limit law. -/
theorem tendsto_latticeMass {μ : ℝ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    {M : ℝ} (hμ : Tendsto μ atTop (𝓝 ν)) (hM : ∀ᶠ T in atTop,
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ T : Measure (ι → ℝ)) ≤ ENNReal.ofReal M)
    {ψ : (ι → ℝ) → ℝ} (hψ : Profile ψ) :
    Tendsto (fun T : ℝ ↦ T ^ (-(1 / 3) : ℝ) *
      ∫ x, latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x ∂(μ T : Measure (ι → ℝ))) atTop
      (𝓝 (∫ x, mass ψ x ∂(ν : Measure (ι → ℝ)))) := by
  have h1 := tendsto_integral_of_lipschitz hμ hM hψ.lipschitz_mass
  have h2 : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 3) : ℝ) *
      ∫ x, latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x ∂(μ T : Measure (ι → ℝ)) -
      ∫ x, mass ψ x ∂(μ T : Measure (ι → ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_scale
    filter_upwards [hM, eventually_gt_atTop 0] with T hT hT0
    have hs : 0 < T ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hT0 _
    have h3 : Integrable (mass ψ) (μ T : Measure (ι → ℝ)) :=
      integrable_of_lipschitz hψ.lipschitz_mass hT
    have h4 : Integrable (fun x ↦ T ^ (-(1 / 3) : ℝ) * latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x -
        mass ψ x) (μ T : Measure (ι → ℝ)) :=
      Integrable.of_bound ((((hψ.measurable_latticeMass hs).const_mul _).sub
        hψ.lipschitz_mass.continuous.measurable).aestronglyMeasurable) (T ^ (-(1 / 3) : ℝ))
        (Eventually.of_forall fun x ↦ hψ.abs_latticeMass_sub_mass_le hs x)
    have h5 : Integrable (fun x ↦ T ^ (-(1 / 3) : ℝ) * latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x)
        (μ T : Measure (ι → ℝ)) := by
      refine (h4.add h3).congr (Eventually.of_forall fun x ↦ ?_)
      change T ^ (-(1 / 3) : ℝ) * latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x - mass ψ x + mass ψ x =
        T ^ (-(1 / 3) : ℝ) * latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x
      exact sub_add_cancel _ _
    rw [← integral_const_mul, ← integral_sub h5 h3]
    have h6 : ‖∫ x, (T ^ (-(1 / 3) : ℝ) * latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x - mass ψ x)
        ∂(μ T : Measure (ι → ℝ))‖ ≤
        T ^ (-(1 / 3) : ℝ) * (μ T : Measure (ι → ℝ)).real univ :=
      norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun x ↦ hψ.abs_latticeMass_sub_mass_le hs x)
    rwa [probReal_univ, mul_one] at h6
  have h3 := h2.add h1
  simpa using h3

/-- **The same limit for all rates**, relative to the hypothesis `ExclusionLimit`. -/
theorem sameLimit : SameLimit := by
  rintro ι _ law ν ψ i₀ κ w J hlaw hψ hJ hw ⟨b, hfall⟩ hsq ⟨B, hκ⟩ k hk c hc
  refine tendsto_of_squeezedBelow (ω := ∫ x, |x i₀| ∂(ν : Measure (ι → ℝ))) (fun c hc ↦ ?_)
    (fun c hc ↦ ?_) hfall hsq hκ hk hc
  · obtain ⟨M, hM⟩ := hlaw.second_moment c hc
    refine (tendsto_latticeMass (hlaw.same_limit c hc) hM hψ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [hJ T hT c hc]
  · obtain ⟨M, hM⟩ := hlaw.second_moment c hc
    refine (tendsto_integral_of_lipschitz (hlaw.same_limit c hc) hM
      (lipschitz_abs_apply i₀)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [hw T hT c hc]

section Rings

variable {β : Type*} {l : Filter β} [NeBot l] {κ₀ b : ℝ} {κ : ℝ → ℝ} {w A J : β → ℝ → ℝ → ℝ → ℝ}
  {w' A' J' : ℝ → ℝ → ℝ → ℝ}

/-- **From the rings to the limit.**  On rings one needs the local comparison, the signs and the
function `A` that measures the size; on the line, for `k = 0`, the laws of the exclusion process. -/
theorem tendsto_of_rings {law : ℝ → ℝ → ProbabilityMeasure (ι → ℝ)}
    {ν : ProbabilityMeasure (ι → ℝ)} {ψ : (ι → ℝ) → ℝ} {i₀ : ι} (hlaw : ExclusionLimit law ν)
    (hψ : Profile ψ) (hκ₀ : 0 ≤ κ₀) (hcomp : ComparedOnRings l κ₀ κ w A J)
    (hA : ∀ N T, 0 < T → ∀ k₁, Measures k₁ 0 (A N T) (w N T))
    (hfall : ∀ N T, 0 < T → Falls (J N T)) (hJ : Near l b J J') (hw : Near l b w w')
    (hJ0 : ∀ T, 0 < T → ∀ c, 0 ≤ c → J' T 0 c =
      ∫ x, latticeMass ψ (T ^ (-(1 / 3) : ℝ)) x ∂(law c T : Measure (ι → ℝ)))
    (hw0 : ∀ T, 0 < T → ∀ c, 0 ≤ c → T ^ (-(1 / 3) : ℝ) * w' T 0 c =
      ∫ x, |x i₀| ∂(law c T : Measure (ι → ℝ)))
    (hκ : ∃ B : ℝ, ∀ᶠ T in atTop, T ^ (-(1 / 3) : ℝ) * κ T ≤ B) {k : ℝ} (hk : 0 ≤ k) {c : ℝ}
    (hc : 0 ≤ c) :
    Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * J' T k c) atTop
      (𝓝 (∫ x, mass ψ x ∂(ν : Measure (ι → ℝ)))) :=
  sameLimit hlaw hψ hJ0 hw0 ⟨2 * b, fun _ hT ↦ fallsUpTo_of_near hJ hfall hT⟩
    (squeezedBelow_of_rings hκ₀ hcomp hA hfall hJ hw) hκ k hk c hc

/-- **The size of the fluctuations, from the rings to the limit.** -/
theorem tendsto_size_of_rings {ω : ℝ} (hκ₀ : 0 ≤ κ₀) (hcomp : ComparedOnRings l κ₀ κ w A J)
    (hA : ∀ N T, 0 < T → ∀ k₁, Measures k₁ 0 (A N T) (w N T))
    (hA' : ∀ T, 0 < T → ∀ k₁, Measures k₁ 0 (A' T) (w' T))
    (hfall : ∀ N T, 0 < T → Falls (A N T)) (hAA : Near l b A A') (hw : Near l b w w')
    (hω : ∀ c, 0 ≤ c → Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * w' T 0 c) atTop (𝓝 ω)) {k : ℝ}
    (hk : 0 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T ↦ T ^ (-(1 / 3) : ℝ) * w' T k c) atTop (𝓝 ω) := by
  have hcomp' : ComparedOnRings l κ₀ (fun _ ↦ κ₀) w A A := by
    intro k₁ hk₁ c₀ hc₀
    obtain ⟨C, η, hC, hη, hη0, h⟩ := hcomp k₁ hk₁ c₀ hc₀
    refine ⟨C, η, hC, hη, hη0, fun n ↦ (h n).mono fun T hT ↦ hT.mono fun N hN ↦ ?_⟩
    obtain ⟨e, he0, he1, h1, -⟩ := hN
    exact ⟨e, he0, he1, h1, h1⟩
  have hκ : ∀ᶠ T : ℝ in atTop, T ^ (-(1 / 3) : ℝ) * κ₀ ≤ 1 := by
    have h1 := tendsto_scale.mul_const κ₀
    rw [zero_mul] at h1
    exact ((tendsto_order.1 h1).2 1 one_pos).mono fun T hT ↦ hT.le
  exact sameSize hω hA' ⟨2 * b, fun _ hT ↦ fallsUpTo_of_near hAA hfall hT⟩
    (squeezedBelow_of_rings hκ₀ hcomp' hA hfall hAA hw) ⟨1, hκ⟩ k hk c hc

end Rings

end GroupApproximation.Growth.Squeeze
