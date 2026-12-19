import GroupApproximation.Taut.Cusp.Length
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The volume of the cusps

`HasDecay μ Q` says that the part of a horoball of depth at least `t` over a bounded part of the
horosphere has volume at most `C exp (-Q t)`, where `C` depends on a lower bound for `t`. For the
quaternionic hyperbolic space of dimension `n` this holds with `Q = 4 n + 2`, for the Cayley plane
with `Q = 22`.

Let `Γ` be a discrete subgroup without torsion of a group of rank one with a `CuspFrame`, and let
`C` be compact. Then the points `b a(-s) k`, where `b` is a gate in `C`, `s ≥ t` and `k ∈ K`, have
volume at most `A exp (-Q t)` as well (`exists_measure_deep_le`). For the gates in `C` belong to
finitely many points at infinity.
-/

open MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace GroupApproximation.Taut.Cusp.CuspFrame

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- The points of depth at least `t` over a bounded part of the horosphere. -/
def tail (F : CuspFrame G) (R t : ℝ) : Set G :=
  {x | ∃ u ∈ F.flat, F.gauge u ≤ R ∧ ∃ s, t ≤ s ∧ ∃ k ∈ F.K, x = u * F.a (-s) * k}

/-- The volume of the cusps decreases like `exp (-Q t)`. -/
def HasDecay (F : CuspFrame G) (μ : Measure G) (Q : ℝ) : Prop :=
  ∀ R T : ℝ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ t : ℝ, T ≤ t → μ (F.tail R t) ≤ C * ENNReal.ofReal (Real.exp (-(Q * t)))

/-- The points of depth at least `t` behind the gates in `C`. -/
def deep (F : CuspFrame G) (Γ : Subgroup G) (c : ℝ) (C : Set G) (t : ℝ) : Set G :=
  {x | ∃ b ∈ C, F.IsGate Γ c b ∧ ∃ s, t ≤ s ∧ ∃ k ∈ F.K, x = b * F.a (-s) * k}

variable {F : CuspFrame G} {Γ : Subgroup G} [IsTopologicalGroup G] [BorelSpace G]

/-- **The volume of the cusps.** -/
theorem exists_measure_deep_le {μ : Measure G} [μ.IsMulLeftInvariant] {Q : ℝ}
    (hQ : F.HasDecay μ Q) (hΓ : Sparse Γ) (hw : ∀ γ ∈ Γ, γ ≠ 1 → Wild γ) {C : Set G}
    (hC : IsCompact C) (c : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ t : ℝ, 0 ≤ t → μ (F.deep Γ c C t) ≤ A * ENNReal.ofReal (Real.exp (-(Q * t))) := by
  have hfin := hΓ.finite_near hC (F.isCompact_size c)
  obtain ⟨T, hT⟩ := F.exists_lev_le (hC.inv.mul hC)
  obtain ⟨R, hR⟩ := F.exists_gauge_le _ ((hC.inv.mul hC).mul
    ((isCompact_Icc (a := -T) (b := T)).image F.continuous_a))
  obtain ⟨V, hV, hVt⟩ := hQ R (-T)
  have key : ∀ γ ∈ Γ, γ ≠ 1 → ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ t : ℝ, 0 ≤ t → μ {x | ∃ b ∈ C,
      b⁻¹ * γ * b ∈ F.flat ∧ ∃ s, t ≤ s ∧ ∃ k ∈ F.K, x = b * F.a (-s) * k} ≤
        A * ENNReal.ofReal (Real.exp (-(Q * t))) := by
    intro γ hγ hγ1
    by_cases hex : ∃ b ∈ C, b⁻¹ * γ * b ∈ F.flat
    · obtain ⟨b₀, hb₀, hf₀⟩ := hex
      refine ⟨V * ENNReal.ofReal (Real.exp (|Q| * T)), ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top,
        fun t ht => ?_⟩
      have hsub : {x | ∃ b ∈ C, b⁻¹ * γ * b ∈ F.flat ∧ ∃ s, t ≤ s ∧ ∃ k ∈ F.K,
          x = b * F.a (-s) * k} ⊆ b₀ • F.tail R (t - T) := by
        rintro x ⟨b, hb, hf, s, hs, k, hk, rfl⟩
        have hp := F.mem_P_of_flat (hw γ hγ hγ1) hf₀ hf.1
        have hpC : b₀⁻¹ * b ∈ C⁻¹ * C := Set.mul_mem_mul (Set.inv_mem_inv.2 hb₀) hb
        have h1 := abs_le.1 (hT _ hpC hp)
        have h2 := F.mul_a_mem_flat hp
        refine ⟨_, ⟨_, h2, hR _ (Set.mul_mem_mul hpC (mem_image_of_mem F.a
          (show -F.lev (b₀⁻¹ * b) ∈ Icc (-T) T from ⟨neg_le_neg h1.2, by linarith [h1.1]⟩)))
            h2.1 h2.2, s - F.lev (b₀⁻¹ * b), by linarith [h1.2], k, hk, rfl⟩, ?_⟩
        change b₀ * (b₀⁻¹ * b * F.a (-F.lev (b₀⁻¹ * b)) * F.a (-(s - F.lev (b₀⁻¹ * b))) * k) =
          b * F.a (-s) * k
        have e : F.a (-s) = F.a (-F.lev (b₀⁻¹ * b)) * F.a (-(s - F.lev (b₀⁻¹ * b))) := by
          rw [← F.a_add]
          congr 1
          ring
        rw [e]
        group
      refine ((measure_mono hsub).trans_eq (measure_smul μ b₀ _)).trans
        ((hVt (t - T) (by linarith)).trans ?_)
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 1 (by
        have h3 := Set.mul_mem_mul (Set.inv_mem_inv.2 hb₀) hb₀
        rwa [inv_mul_cancel] at h3) F.P.one_mem)
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) V
      have h4 := mul_le_mul_of_nonneg_right (le_abs_self Q) hT0
      linarith
    · refine ⟨0, ENNReal.zero_ne_top, fun t _ => ?_⟩
      have h1 : {x | ∃ b ∈ C, b⁻¹ * γ * b ∈ F.flat ∧ ∃ s, t ≤ s ∧ ∃ k ∈ F.K,
          x = b * F.a (-s) * k} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro x ⟨b, hb, hf, -⟩
        exact hex ⟨b, hb, hf⟩
      rw [h1, measure_empty]
      exact zero_le
  choose! A hA hAt using key
  have hfin' := hfin.subset (Set.sdiff_subset (t := {1}))
  refine ⟨∑ γ ∈ hfin'.toFinset, A γ, ENNReal.sum_ne_top.2 fun γ hγ => ?_, fun t ht => ?_⟩
  · have h1 := hfin'.mem_toFinset.1 hγ
    exact hA γ h1.1.1 h1.2
  · have h1 : F.deep Γ c C t ⊆ ⋃ γ ∈ hfin'.toFinset, {x | ∃ b ∈ C, b⁻¹ * γ * b ∈ F.flat ∧
        ∃ s, t ≤ s ∧ ∃ k ∈ F.K, x = b * F.a (-s) * k} := by
      rintro x ⟨b, hb, ⟨γ, k1, k2, k3, k4⟩, hx⟩
      exact mem_iUnion₂.2 ⟨γ, hfin'.mem_toFinset.2 ⟨⟨k1, b, hb, k4⟩, k2⟩, b, hb, k3, hx⟩
    refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ => ?_
    have h2 := hfin'.mem_toFinset.1 hγ
    exact hAt γ h2.1.1 h2.2 t ht

end GroupApproximation.Taut.Cusp.CuspFrame
