import Mathlib

/-!
# Ergodic actions are uniformly ergodic

Let a group act by measure preserving maps on a probability space, and let the action be
ergodic. Then for every measurable set `Z` the group moves a part of `Z` of measure at least
`μ Z * (1 - μ Z)`, up to an arbitrarily small loss, out of `Z`. The bound depends only on the
measure of `Z`.

The proof takes the point of least norm in the closed convex hull of the translates of the
indicator function of `Z` in `L²`. It is invariant, so it is constant, and the constant is `μ Z`.
-/

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace KerrLi

/-- A complete convex set that is mapped into itself by norm preserving maps contains a common
fixed point, namely its point of least norm. -/
theorem exists_fixed_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) {ι : Type*}
    (U : ι → E → E) (hnorm : ∀ i x, ‖U i x‖ = ‖x‖) (hU : ∀ i, ∀ x ∈ K, U i x ∈ K) :
    ∃ v ∈ K, ∀ i, U i v = v := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hconv 0
  refine ⟨v, hv, fun i ↦ ?_⟩
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).1 hmin (U i v) (hU i v hv)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
  have h2 := norm_sub_sq_real (U i v) v
  rw [hnorm, real_inner_comm] at h2
  have h3 : ‖U i v - v‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3))

/-- A function that is invariant, up to null sets, under an ergodic family of maps is constant,
up to a null set. -/
theorem exists_ae_eq_const {Γ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Γ → Ω → Ω)
    (herg : ∀ Z : Set Ω, MeasurableSet Z →
      (∀ g : Γ, μ (symmDiff (T g ⁻¹' Z) Z) = 0) → μ Z = 0 ∨ μ Z = 1)
    {v : Ω → ℝ} (hv : Measurable v) (hinv : ∀ g, v =ᵐ[μ] v ∘ T g) :
    ∃ κ : ℝ, v =ᵐ[μ] Function.const Ω κ := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have hP : MeasurableSet (v ⁻¹' U) := hv hU
  have h := herg (v ⁻¹' U) hP fun g ↦ by
    rw [measure_symmDiff_eq_zero_iff]
    refine eventuallyEq_set.2 ((hinv g).mono fun x hx ↦ ?_)
    rw [Function.comp_apply] at hx
    rw [mem_preimage, mem_preimage, mem_preimage, ← hx]
  rcases h with h | h
  · right
    exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun x hx ↦ hx
  · left
    exact (mem_ae_iff_prob_eq_one hP).2 h

theorem indicatorConstLp_congr_set {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set Ω}
    (h : s = t) (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) :
    indicatorConstLp 2 hs hμs (1 : ℝ) = indicatorConstLp 2 ht hμt (1 : ℝ) := by
  subst h
  rfl

/-- **Uniform ergodicity.** If a group acts ergodically by measure preserving maps, then it moves
a part of `Z` of measure almost `μ Z * (1 - μ Z)` out of `Z`. -/
theorem exists_moved_of_ergodic {Γ Ω : Type*} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hmp : ∀ g : Γ, MeasurePreserving (fun x : Ω ↦ g • x) μ μ)
    (herg : ∀ Z : Set Ω, MeasurableSet Z →
      (∀ g : Γ, μ (symmDiff ((fun x : Ω ↦ g • x) ⁻¹' Z) Z) = 0) → μ Z = 0 ∨ μ Z = 1)
    {Z : Set Ω} (hZ : MeasurableSet Z) {c : ℝ} (hc : c < μ.real Z * (1 - μ.real Z)) :
    ∃ g : Γ, c < μ.real (Z \ (fun x : Ω ↦ g • x) ⁻¹' Z) := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  -- the translates of the indicator function
  let f : Lp ℝ 2 μ := indicatorConstLp 2 hZ (measure_ne_top μ Z) (1 : ℝ)
  let one : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1 : ℝ)
  let U : Γ → Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := fun g ↦
    Lp.compMeasurePreservingₗᵢ ℝ (fun x : Ω ↦ g • x) (hmp g)
  have hUf : ∀ g, U g f = indicatorConstLp 2 (hZ.preimage (hmp g).measurable)
      (measure_ne_top μ _) (1 : ℝ) := fun g ↦
    Lp.indicatorConstLp_compMeasurePreserving hZ (measure_ne_top μ Z) (1 : ℝ) (hmp g)
  have hUmul : ∀ g h, U g (U h f) = U (h * g) f := by
    intro g h
    rw [hUf h, hUf (h * g)]
    refine (Lp.indicatorConstLp_compMeasurePreserving (hZ.preimage (hmp h).measurable)
      (measure_ne_top μ _) (1 : ℝ) (hmp g)).trans
      (indicatorConstLp_congr_set ?_ _ _ _ _)
    ext x
    simp only [mem_preimage, mul_smul]
  -- the closed convex hull
  let K : Set (Lp ℝ 2 μ) := closure (convexHull ℝ (range fun g ↦ U g f))
  have hsub : (range fun g ↦ U g f) ⊆ K := (subset_convexHull ℝ _).trans subset_closure
  have hKconv : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hmin : ∀ {C : Set (Lp ℝ 2 μ)}, (∀ g, U g f ∈ C) → Convex ℝ C → IsClosed C → K ⊆ C := by
    intro C hC hconv hcl
    exact closure_minimal (convexHull_min (range_subset_iff.2 hC) hconv) hcl
  have hhalf : ∀ (a : Lp ℝ 2 μ) (r : ℝ), (∀ g, r ≤ ⟪a, U g f⟫_ℝ) → ∀ u ∈ K, r ≤ ⟪a, u⟫_ℝ := by
    intro a r hr u hu
    have hlin : IsLinearMap ℝ fun w : Lp ℝ 2 μ ↦ ⟪a, w⟫_ℝ :=
      ⟨fun x y ↦ inner_add_right a x y, fun s x ↦ real_inner_smul_right a x s⟩
    exact hmin (C := {w | r ≤ ⟪a, w⟫_ℝ}) hr (convex_halfSpace_ge hlin r)
      (isClosed_le continuous_const (continuous_const.inner continuous_id)) hu
  have hUK : ∀ g, ∀ u ∈ K, U g u ∈ K := by
    intro g u hu
    refine hmin (C := U g ⁻¹' K) (fun h ↦ ?_) (hKconv.linear_preimage (U g).toLinearMap)
      (isClosed_closure.preimage (U g).continuous) hu
    rw [mem_preimage, hUmul]
    exact hsub ⟨h * g, rfl⟩
  -- the invariant vector is constant
  obtain ⟨v, hvK, hv⟩ := exists_fixed_of_convex (K := K) ⟨U 1 f, hsub ⟨1, rfl⟩⟩
    isClosed_closure.isComplete hKconv (fun g ↦ U g) (fun g x ↦ (U g).norm_map x) hUK
  obtain ⟨κ, hκ⟩ := exists_ae_eq_const μ (fun (g : Γ) (x : Ω) ↦ g • x) herg
    (Lp.stronglyMeasurable v).measurable fun g ↦ by
      have h : (U g v : Ω → ℝ) =ᵐ[μ] v ∘ fun x : Ω ↦ g • x :=
        Lp.coeFn_compMeasurePreserving v (hmp g)
      have h' : U g v = v := hv g
      rwa [h'] at h
  have hint : ∀ {A : Set Ω} (hA : MeasurableSet A),
      ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ), v⟫_ℝ = μ.real A * κ := by
    intro A hA
    rw [L2.inner_indicatorConstLp_one,
      setIntegral_congr_ae (g := fun _ ↦ κ) hA (hκ.mono fun x hx _ ↦ hx), setIntegral_const,
      smul_eq_mul]
  have hin : ∀ {A : Set Ω} (hA : MeasurableSet A) (g : Γ),
      ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ), U g f⟫_ℝ =
        μ.real (A ∩ (fun x : Ω ↦ g • x) ⁻¹' Z) := by
    intro A hA g
    rw [hUf g]
    exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hA
      (hZ.preimage (hmp g).measurable) (measure_ne_top μ _) (measure_ne_top μ _)
  -- the constant is the measure of `Z`
  have hone : ∀ g, ⟪one, U g f⟫_ℝ = μ.real Z := by
    intro g
    refine (hin MeasurableSet.univ g).trans ?_
    rw [univ_inter, measureReal_def, measureReal_def,
      (hmp g).measure_preimage hZ.nullMeasurableSet]
  have h1 := hhalf one (μ.real Z) (fun g ↦ (hone g).ge) v hvK
  have h2 := hhalf (-one) (-μ.real Z)
    (fun g ↦ by rw [inner_neg_left, hone g]) v hvK
  rw [inner_neg_left] at h2
  have h3 : ⟪one, v⟫_ℝ = μ.real univ * κ := hint MeasurableSet.univ
  rw [probReal_univ, one_mul] at h3
  have hκZ : κ = μ.real Z := by linarith
  -- the pairing with the indicator function of `Z`
  have h4 := hhalf f (μ.real Z - c) (fun g ↦ by
    have h7 : ⟪f, U g f⟫_ℝ = μ.real (Z ∩ (fun x : Ω ↦ g • x) ⁻¹' Z) := hin hZ g
    rw [h7]
    have h5 := measureReal_inter_add_sdiff (μ := μ) (s := Z) (hZ.preimage (hmp g).measurable)
    have h6 := hcon g
    linarith) v hvK
  have h8 : ⟪f, v⟫_ℝ = μ.real Z * κ := hint hZ
  rw [h8, hκZ] at h4
  nlinarith

end KerrLi
