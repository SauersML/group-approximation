import GroupApproximation.Growth.Squeeze.Statement
import GroupApproximation.Growth.Squeeze.Step
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The mass of a profile

For a profile `ψ` and fixed heights `x` the function `r ↦ ψ (r + x)` is a step on the line, and
`mass ψ x` is half its gap. Because the gap grows exactly by `s` under a shift by `s`, `mass ψ` is
Lipschitz with constant `1` (`Profile.lipschitz_mass`), and the sum over the even heights differs
from it by at most the mesh (`Profile.abs_latticeMass_sub_mass_le`). Neither uses that `ψ` is
continuous.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology

namespace GroupApproximation.Growth.Squeeze

theorem mass_eq_gap {ι : Type} (ψ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    mass ψ x = 1 / 2 * gap fun r ↦ ψ fun i ↦ r + x i := rfl

variable {ι : Type} [Fintype ι] {ψ : (ι → ℝ) → ℝ}

theorem abs_apply_le (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  have h := norm_le_pi_norm x i
  rwa [Real.norm_eq_abs] at h

namespace Profile

theorem step (hψ : Profile ψ) (x : ι → ℝ) : Step fun r ↦ ψ fun i ↦ r + x i := by
  obtain ⟨K, h1, h0⟩ := hψ.ends
  refine ⟨fun r r' h ↦ hψ.mono fun i ↦ ?_, |K| + ‖x‖, by positivity,
    fun r hr ↦ h1 _ fun i ↦ ?_, fun r hr ↦ h0 _ fun i ↦ ?_⟩
  · change r + x i ≤ r' + x i
    linarith
  · have h2 := (abs_le.1 (abs_apply_le x i)).1
    have h3 := le_abs_self K
    linarith
  · have h2 := (abs_le.1 (abs_apply_le x i)).2
    have h3 := le_abs_self K
    linarith

/-- The mass is Lipschitz, although the profile need not be continuous. -/
theorem lipschitz_mass (hψ : Profile ψ) : LipschitzWith 1 (mass ψ) := by
  refine LipschitzWith.of_le_add fun x y ↦ ?_
  have h1 : gap (fun r ↦ ψ fun i ↦ r + x i) ≤ gap (fun r ↦ ψ fun i ↦ r + dist x y + y i) := by
    refine (hψ.step x).gap_le_gap ((hψ.step y).shift (dist x y)) fun r ↦ hψ.mono fun i ↦ ?_
    change r + x i ≤ r + dist x y + y i
    have h2 := (abs_le.1 (abs_apply_le (x - y) i)).2
    rw [Pi.sub_apply, ← dist_eq_norm] at h2
    linarith
  have h2 : gap (fun r ↦ ψ fun i ↦ r + dist x y + y i) =
      gap (fun r ↦ ψ fun i ↦ r + y i) + dist x y := (hψ.step y).gap_shift dist_nonneg
  have h3 : 0 ≤ dist x y := dist_nonneg
  rw [mass_eq_gap, mass_eq_gap]
  linarith

/-- The sum in `latticeMass` converges, and its value is a gap. -/
theorem hasSum_latticeMass (hψ : Profile ψ) {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    HasSum (fun u : ℤ ↦ ψ (fun i ↦ ε * (2 * u) + x i) - if 0 ≤ u then 1 else 0)
      (gap fun r ↦ ψ fun i ↦ 2 * ε * (⌊r⌋ : ℝ) + x i) := by
  have h1 := ((hψ.step x).scale (δ := 2 * ε) (by positivity)).hasSum
  have h2 : (fun u : ℤ ↦ ψ (fun i ↦ ε * (2 * u) + x i) - if 0 ≤ u then (1 : ℝ) else 0) =
      fun u : ℤ ↦ ψ (fun i ↦ 2 * ε * (u : ℝ) + x i) - if 0 ≤ u then (1 : ℝ) else 0 := by
    funext u
    have h3 : ε * (2 * (u : ℝ)) = 2 * ε * u := by ring
    rw [h3]
  rw [h2]
  exact h1

/-- **The sum over the even heights and the integral differ by at most the mesh.** -/
theorem abs_latticeMass_sub_mass_le (hψ : Profile ψ) {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    |ε * latticeMass ψ ε x - mass ψ x| ≤ ε := by
  have h1 : latticeMass ψ ε x = gap fun r ↦ ψ fun i ↦ 2 * ε * (⌊r⌋ : ℝ) + x i :=
    (hψ.hasSum_latticeMass hε x).tsum_eq
  have h2 := (hψ.step x).scale (δ := 2 * ε) (by positivity)
  have h3 : 2 * ε * gap (fun r ↦ ψ fun i ↦ 2 * ε * r + x i) = gap fun r ↦ ψ fun i ↦ r + x i :=
    Step.gap_scale (fun r ↦ ψ fun i ↦ r + x i) (by positivity)
  have h4 : gap (fun r ↦ ψ fun i ↦ 2 * ε * (⌊r⌋ : ℝ) + x i) ≤
      gap fun r ↦ ψ fun i ↦ 2 * ε * r + x i := h2.gap_floor_le
  have h5 : gap (fun r ↦ ψ fun i ↦ 2 * ε * r + x i) ≤
      gap (fun r ↦ ψ fun i ↦ 2 * ε * (⌊r⌋ : ℝ) + x i) + 1 := h2.le_gap_floor
  rw [mass_eq_gap, ← h3, h1]
  have h6 := mul_le_mul_of_nonneg_left h4 hε.le
  have h7 := mul_le_mul_of_nonneg_left h5 hε.le
  rw [abs_le]
  constructor <;> linarith

theorem measurable_latticeMass (hψ : Profile ψ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (latticeMass ψ ε) := by
  have h1 : ∀ s : Finset ℤ, Measurable fun x : ι → ℝ ↦
      ∑ u ∈ s, (ψ (fun i ↦ ε * (2 * u) + x i) - if 0 ≤ u then 1 else 0) := by
    intro s
    refine Finset.measurable_fun_sum s fun u _ ↦ ?_
    exact (hψ.measurable.comp (measurable_pi_lambda (fun (x : ι → ℝ) i ↦ ε * (2 * (u : ℝ)) + x i)
      fun i ↦ measurable_const.add (measurable_pi_apply i))).sub measurable_const
  refine measurable_of_tendsto_metrizable' atTop h1 (tendsto_pi_nhds.2 fun x ↦ ?_)
  exact (hψ.hasSum_latticeMass hε x).summable.hasSum

end Profile

end GroupApproximation.Growth.Squeeze
