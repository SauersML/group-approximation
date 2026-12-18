/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import KExclusionFlux.Growth.Neighbours.Measurable
public import KExclusionFlux.KExclusion.Line.Exists

/-!
# K-exclusion: from boxes to the line

`crossings K η Λ T i` is the number of particles that have crossed the bond `i` up to the time `T`,
if only the clocks of the bonds in `Λ` count.

* `follows_crossings`: this is the path with these clocks only.
* `aemeasurable_crossings`: it is measurable up to a set of measure zero, for every `Λ`.
* `ae_crossings_le`: it is at most the number of rings of the bond `i`, whose mean is finite
  (`integrable_ringCount`).
* `ae_eventually_crossings`: for almost all readings the box from `-n` to `n` gives the same number
  as the whole line, for all large `n`.
* `tendsto_integral_crossings`: so the means in the boxes converge to the mean on the line.
* `crossed_ae_eq`, `integrable_crossed`: the number `crossed` in the statement is the one for all
  clocks, and its mean is finite.
* `ae_exists_block`: for almost all readings and every `T` there are finitely many bonds whose rings
  up to `T` decide the number `crossed`.
* `crossed_hear`: if only the clocks in `Λ` are heard, then `crossed` is `crossings` for `Λ`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion

open Growth.Line (Reading)
open Growth.Neighbours (Observable Sparse Follows course only only_univ follows_course
  aemeasurable_course course_congr eventually_course_only)

/-! ### What the clocks show is measurable -/

theorem observable_ringsAt : Observable (RingsAt : Clocks → ℤ → ℝ≥0 → Prop) := by
  intro i a b
  have hm : MeasurableSet {ρ : Reading | ∃ k, ρ.2 k ∈ Ioc (a : ℝ) b} := by
    refine Growth.Line.measurableSet_rings.2 fun m ↦ ?_
    have e : @Sigma.mk ℕ (fun k ↦ Fin k → ℝ) m ⁻¹' {ρ : Reading | ∃ k, ρ.2 k ∈ Ioc (a : ℝ) b} =
        ⋃ k : Fin m, (fun g : Fin m → ℝ ↦ g k) ⁻¹' Ioc (a : ℝ) b := by
      ext g
      constructor
      · rintro ⟨k, hk⟩
        exact mem_iUnion.2 ⟨k, hk⟩
      · intro h
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact ⟨k, hk⟩
    rw [e]
    exact MeasurableSet.iUnion fun k ↦ measurable_pi_apply k measurableSet_Ioc
  have e : {ω : Clocks | ∃ r, a < r ∧ r ≤ b ∧ RingsAt ω i r} =
      ⋃ n : ℕ, (fun ω : Clocks ↦ ω (i, n)) ⁻¹' {ρ : Reading | ∃ k, ρ.2 k ∈ Ioc (a : ℝ) b} := by
    ext ω
    constructor
    · rintro ⟨r, h₁, h₂, n, k, hk⟩
      have h₃ : (ω (i, n)).2 k ∈ Ioc (a : ℝ) b := by
        rw [hk]
        exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
      exact mem_iUnion.2 ⟨n, k, h₃⟩
    · intro h
      obtain ⟨n, k, h₁, h₂⟩ := mem_iUnion.1 h
      have h₀ : (0 : ℝ) ≤ (ω (i, n)).2 k := (NNReal.coe_nonneg a).trans h₁.le
      have h₃ : ((Real.toNNReal ((ω (i, n)).2 k) : ℝ≥0) : ℝ) = (ω (i, n)).2 k :=
        Real.coe_toNNReal _ h₀
      refine ⟨Real.toNNReal ((ω (i, n)).2 k), ?_, ?_, n, k, h₃.symm⟩
      · rw [← NNReal.coe_lt_coe, h₃]
        exact h₁
      · rw [← NNReal.coe_le_coe, h₃]
        exact h₂
  rw [e]
  exact MeasurableSet.iUnion fun n ↦ measurable_pi_apply (i, n) hm

/-! ### The number of rings -/

/-- The number of rings of the bond `i` up to the time `N`. -/
def ringCount (ω : Clocks) (i : ℤ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, (ω (i, n)).1

theorem integrable_ringCount (i : ℤ) (N : ℕ) :
    Integrable (fun ω ↦ (ringCount ω i N : ℝ)) law := by
  have h : ∀ n : ℕ, Integrable (fun ω : Clocks ↦ ((ω (i, n)).1 : ℝ)) law := by
    intro n
    have h₁ := (Growth.Line.integral_ring_sum
      (fun e : ℤ × ℕ ↦ volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1))) (i, n) (Φ := fun _ _ ↦ 1)
      (C := 1) measurable_const fun _ _ ↦ by simp).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h₁
    exact h₁
  have e : (fun ω : Clocks ↦ (ringCount ω i N : ℝ)) =
      fun ω ↦ ∑ n ∈ Finset.range N, ((ω (i, n)).1 : ℝ) := by
    funext ω
    exact Nat.cast_sum _ _
  rw [e]
  exact integrable_finsetSum _ fun n _ ↦ h n

theorem ncard_rings_le {ω : Clocks} (hω : Proper ω) (i : ℤ) {t : ℝ≥0} {N : ℕ} (ht : t ≤ N) :
    {r | r ≤ t ∧ RingsAt ω i r}.ncard ≤ ringCount ω i N := by
  classical
  have hsub : {r | r ≤ t ∧ RingsAt ω i r} ⊆ ((Finset.range N).biUnion fun n ↦
      Finset.univ.image fun k ↦ Real.toNNReal ((ω (i, n)).2 k) : Finset ℝ≥0) := by
    rintro r ⟨hr, hr'⟩
    obtain ⟨n, hn, k, hk⟩ := hω.exists_lt hr' (hr.trans ht)
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 hn, ?_⟩)
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ k,
      (congrArg Real.toNNReal hk).trans Real.toNNReal_coe⟩
  refine (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ ↦ ?_)
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin]

/-! ### The crossings with some of the clocks -/

/-- The number of particles that have crossed the bond `i` up to the time `T`, if only the clocks of
the bonds in `Λ` count. -/
noncomputable def crossings (K : ℕ) (η : ℤ → ℕ) (Λ : Set ℤ) (T : ℝ≥0) (i : ℤ) (ω : Clocks) : ℕ :=
  course (jump K η) (fun _ ↦ 0) (only Λ (RingsAt ω)) T i

variable {K : ℕ} {η : ℤ → ℕ}

theorem follows_crossings {ω : Clocks} (hω : Sparse (RingsAt ω)) (Λ : Set ℤ) :
    Follows (jump K η) (fun _ ↦ 0) (only Λ (RingsAt ω)) fun t i ↦ crossings K η Λ t i ω :=
  follows_course (hω.only Λ)

theorem aemeasurable_crossings (Λ : Set ℤ) (T : ℝ≥0) (i : ℤ) :
    AEMeasurable (crossings K η Λ T i) law :=
  aemeasurable_course (observable_ringsAt.only Λ) (ae_sparse.mono fun _ h ↦ h.only Λ) T i

/-- There are at most as many crossings as rings. -/
theorem ae_crossings_le {T : ℝ≥0} {N : ℕ} (hT : T ≤ N) (i : ℤ) :
    ∀ᵐ ω ∂law, ∀ Λ : Set ℤ, crossings K η Λ T i ω ≤ ringCount ω i N := by
  filter_upwards [ae_sparse, ae_proper] with ω hω hω' Λ
  have h₁ := (follows_crossings (K := K) (η := η) hω Λ).le_ncard (jump_le K η) (hω.only Λ) T i
  have h₂ : {r | r ≤ T ∧ only Λ (RingsAt ω) i r}.ncard ≤ {r | r ≤ T ∧ RingsAt ω i r}.ncard :=
    ncard_le_ncard (fun r hr ↦ ⟨hr.1, hr.2.2⟩) (hω.finite i T)
  have h₃ := ncard_rings_le hω' i hT
  have h₄ : crossings K η Λ T i ω ≤ 0 + {r | r ≤ T ∧ only Λ (RingsAt ω) i r}.ncard := h₁
  omega

theorem aestronglyMeasurable_crossings (Λ : Set ℤ) (T : ℝ≥0) (i : ℤ) :
    AEStronglyMeasurable (fun ω ↦ (crossings K η Λ T i ω : ℝ)) law := by
  have h : Measurable fun n : ℕ ↦ (n : ℝ) := measurable_of_countable _
  exact (h.comp_aemeasurable (aemeasurable_crossings Λ T i)).aestronglyMeasurable

theorem ae_norm_crossings_le {T : ℝ≥0} {N : ℕ} (hT : T ≤ N) (i : ℤ) (Λ : Set ℤ) :
    ∀ᵐ ω ∂law, ‖(crossings K η Λ T i ω : ℝ)‖ ≤ (ringCount ω i N : ℝ) := by
  filter_upwards [ae_crossings_le (K := K) (η := η) hT i] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω Λ

theorem integrable_crossings (Λ : Set ℤ) (T : ℝ≥0) (i : ℤ) :
    Integrable (fun ω ↦ (crossings K η Λ T i ω : ℝ)) law := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  exact (integrable_ringCount i N).mono' (aestronglyMeasurable_crossings Λ T i)
    (ae_norm_crossings_le hN i Λ)

/-! ### From boxes to the line -/

/-- **For almost all readings a large box gives the same number as the whole line.** -/
theorem ae_eventually_crossings : ∀ᵐ ω ∂law, ∀ (T : ℝ≥0) (i : ℤ), ∀ᶠ n : ℕ in atTop,
    crossings K η (Icc (-(n : ℤ)) n) T i ω = crossings K η univ T i ω := by
  filter_upwards [ae_sparse] with ω hω T i
  filter_upwards [eventually_course_only (u := jump K η) (x₀ := fun _ ↦ 0) hω T i] with n hn
  unfold crossings
  rw [only_univ]
  exact hn

/-- **The means in the boxes converge to the mean on the line.** -/
theorem tendsto_integral_crossings (T : ℝ≥0) (i : ℤ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (crossings K η (Icc (-(n : ℤ)) n) T i ω : ℝ) ∂law) atTop
      (𝓝 (∫ ω, (crossings K η univ T i ω : ℝ) ∂law)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (ringCount ω i N : ℝ))
    (fun n ↦ aestronglyMeasurable_crossings _ T i) (integrable_ringCount i N)
    (fun n ↦ ae_norm_crossings_le hN i _) ?_
  filter_upwards [ae_eventually_crossings (K := K) (η := η)] with ω hω
  exact tendsto_const_nhds.congr' ((hω T i).mono fun n hn ↦ congrArg Nat.cast hn.symm)

/-! ### The number in the statement -/

theorem crossed_ae_eq (T : ℝ≥0) : crossed K η T =ᵐ[law] crossings K η univ T 0 := by
  filter_upwards [ae_sparse] with ω hω
  unfold crossings
  rw [only_univ]
  exact crossed_eq hω T

/-- The mean number of crossings is finite. -/
theorem integrable_crossed (T : ℝ≥0) : Integrable (fun ω ↦ (crossed K η T ω : ℝ)) law := by
  refine (integrable_crossings (K := K) (η := η) univ T 0).congr ?_
  filter_upwards [crossed_ae_eq (K := K) (η := η) T] with ω hω
  exact congrArg Nat.cast hω.symm

/-- The mean number of crossings is the limit of the means in the boxes. -/
theorem tendsto_integral_crossed (T : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (crossings K η (Icc (-(n : ℤ)) n) T 0 ω : ℝ) ∂law) atTop
      (𝓝 (∫ ω, (crossed K η T ω : ℝ) ∂law)) := by
  have h : ∫ ω, (crossed K η T ω : ℝ) ∂law = ∫ ω, (crossings K η univ T 0 ω : ℝ) ∂law := by
    refine integral_congr_ae ?_
    filter_upwards [crossed_ae_eq (K := K) (η := η) T] with ω hω
    exact congrArg Nat.cast hω
  rw [h]
  exact tendsto_integral_crossings T 0

/-! ### Finitely many bonds decide -/

/-- **For almost all readings and every `T` there are finitely many bonds whose rings up to `T`
decide the number of crossings.**  The other reading has to be sparse too: `crossed` is zero by
definition if there is not exactly one course of events, and this can be spoiled far away. -/
theorem ae_exists_block : ∀ᵐ ω ∂law, ∀ T : ℝ≥0, ∃ B : Finset ℤ, ∀ ω' : Clocks,
    Sparse (RingsAt ω') → (∀ i ∈ B, ∀ r, r ≤ T → (RingsAt ω' i r ↔ RingsAt ω i r)) →
      crossed K η T ω' = crossed K η T ω := by
  filter_upwards [ae_sparse] with ω hω T
  obtain ⟨a, ha, ha'⟩ := hω.left 0 T
  obtain ⟨b, hb, hb'⟩ := hω.right 0 T
  refine ⟨Finset.Icc a b, fun ω' hω' h ↦ ?_⟩
  rw [crossed_eq hω', crossed_eq hω]
  exact (course_congr hω hω' ha' hb' (fun j hj hj' r hr ↦
    (h j (Finset.mem_Icc.2 ⟨hj, hj'⟩) r hr).symm) le_rfl ha hb).symm

open Classical in
/-- The reading in which only the clocks of the bonds in `Λ` are heard. -/
noncomputable def hear (Λ : Set ℤ) (ω : Clocks) : Clocks := fun e ↦
  if e.1 ∈ Λ then ω e else ⟨0, fun k ↦ k.elim0⟩

theorem ringsAt_hear (Λ : Set ℤ) (ω : Clocks) : RingsAt (hear Λ ω) = only Λ (RingsAt ω) := by
  funext i r
  refine propext ?_
  by_cases h : i ∈ Λ
  · have e : ∀ n : ℕ, hear Λ ω (i, n) = ω (i, n) := by
      intro n
      unfold hear
      exact if_pos h
    have h₁ : RingsAt (hear Λ ω) i r ↔ RingsAt ω i r := exists_congr fun n ↦
      iff_of_eq (congrArg (fun ρ : Reading ↦ ∃ k, ρ.2 k = (r : ℝ)) (e n))
    exact ⟨fun h' ↦ ⟨h, h₁.1 h'⟩, fun h' ↦ h₁.2 h'.2⟩
  · have e : ∀ n : ℕ, (hear Λ ω (i, n)).1 = 0 := by
      intro n
      unfold hear
      rw [if_neg h]
    constructor
    · rintro ⟨n, k, _⟩
      exact (Fin.cast (e n) k).elim0
    · intro h'
      exact absurd h'.1 h

theorem sparse_hear {ω : Clocks} (hω : Sparse (RingsAt ω)) (Λ : Set ℤ) :
    Sparse (RingsAt (hear Λ ω)) := by
  rw [ringsAt_hear]
  exact hω.only Λ

/-- If only the clocks in `Λ` are heard, the number in the statement is `crossings` for `Λ`. -/
theorem crossed_hear {ω : Clocks} (hω : Sparse (RingsAt ω)) (Λ : Set ℤ) (T : ℝ≥0) :
    crossed K η T (hear Λ ω) = crossings K η Λ T 0 ω := by
  unfold crossings
  rw [crossed_eq (sparse_hear hω Λ), ringsAt_hear]

end KExclusionFlux.KExclusion
