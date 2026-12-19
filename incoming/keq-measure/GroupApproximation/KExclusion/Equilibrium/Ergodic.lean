import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import GroupApproximation.KExclusion.Equilibrium.Rows

/-!
# When a law that stays is ergodic under the shift

A random motion of rows keeps a law `ν`, and the shift keeps it, too.  Suppose that

* for each fixed time, far places are nearly independent, even if they belong to two different
  starts that see the same clocks (`far`), and
* two independent starts with the law `ν` that see the same clocks become equal at finitely many
  given places, with a probability as close to one as one likes (`meet`).

Then `ν` is ergodic under the shift.

*Proof.*  Let `A` be a set of rows that the shift does not change, and let `x`, `y` be independent
with the law `ν`.  After a long time the two rows agree at the places that nearly decide about `A`,
so `x ∈ A` and `y ∉ A` hardly ever happen together.  But whether `x ∈ A` can also be read off far
away, where it is nearly independent of what `y` shows near `0`.  So `ν A * (1 - ν A) = 0`.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

namespace GroupApproximation.KExclusion.Equilibrium

/-- A measurable set of rows is, up to a small error, decided by finitely many places. -/
theorem exists_places {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν] {A : Set (ℤ → ℕ)}
    (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℤ) (B : Set (F → ℕ)), MeasurableSet B ∧
      ν.real ((F.restrict ⁻¹' B : Set (ℤ → ℕ)) ∆ A) ≤ ε := by
  obtain ⟨T, hT, hTA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
    (isSetRing_measurableCylinders (α := fun _ : ℤ ↦ ℕ))
    ⟨{univ}, countable_singleton _,
      singleton_subset_iff.2 (univ_mem_measurableCylinders (fun _ : ℤ ↦ ℕ)), by simp⟩
    generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 hε)
  obtain ⟨F, B, hB, rfl⟩ := (mem_measurableCylinders T).1 hT
  exact ⟨F, B, hB, ENNReal.toReal_le_of_le_ofReal hε.le hTA.le⟩

theorem abs_real_sub_real_le {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν] (A B : Set (ℤ → ℕ)) :
    |ν.real A - ν.real B| ≤ ν.real (A ∆ B) := by
  have h1 : A ⊆ B ∪ A ∆ B := fun x hx ↦ by
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr (mem_symmDiff.2 (Or.inl ⟨hx, h⟩))
  have h2 : B ⊆ A ∪ A ∆ B := fun x hx ↦ by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (mem_symmDiff.2 (Or.inr ⟨hx, h⟩))
  have h3 := (measureReal_mono (μ := ν) h1).trans (measureReal_union_le _ _)
  have h4 := (measureReal_mono (μ := ν) h2).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

theorem iterate_shift_preimage {A : Set (ℤ → ℕ)} (hA : shift ⁻¹' A = A) (m : ℕ) :
    shift^[m] ⁻¹' A = A := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ, preimage_comp, ih, hA]

variable {W : Type*} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {Q : Set (ℤ → ℕ)} {G : ℝ≥0 → (ℤ → ℕ) × W → ℤ → ℕ} {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν]

/-- **A law that stays is ergodic under the shift,** if far places are nearly independent at each
time, and if two independent starts with the same clocks become equal at each place. -/
theorem ergodic_of_far_of_meet (hG : ∀ t, Measurable (G t)) (hνQ : ν Qᶜ = 0)
    (hνS : ν.map shift = ν) (hν : ∀ t, (ν.prod P).map (G t) = ν)
    (far : ∀ (t : ℝ≥0) (F : Finset ℤ) (ε : ℝ), 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      ∀ x ∈ Q, ∀ y ∈ Q, ∀ A B : Set (F → ℕ),
        |P.real {w | F.restrict (shift^[m] (G t (x, w))) ∈ A ∧ F.restrict (G t (y, w)) ∈ B} -
          P.real {w | F.restrict (shift^[m] (G t (x, w))) ∈ A} *
            P.real {w | F.restrict (G t (y, w)) ∈ B}| ≤ ε)
    (meet : ∀ (F : Finset ℤ) (ε : ℝ), 0 < ε → ∃ t : ℝ≥0,
      ((ν.prod ν).prod P).real {z | ∃ i ∈ F, G t (z.1.1, z.2) i ≠ G t (z.1.2, z.2) i} ≤ ε) :
    Ergodic shift ν := by
  have hS : MeasurePreserving shift ν ν := ⟨measurable_shift, hνS⟩
  -- the probability of a set that the shift does not change
  have key : ∀ A : Set (ℤ → ℕ), MeasurableSet A → shift ⁻¹' A = A →
      ν.real A * (1 - ν.real A) = 0 := by
    intro A hA hAS
    have h0 : 0 ≤ ν.real A := measureReal_nonneg
    have h1 : ν.real A ≤ 1 := measureReal_le_one
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (mul_nonneg h0 (sub_nonneg.2 h1))
    obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 5 * ε = δ := ⟨δ / 5, by positivity, by ring⟩
    obtain ⟨F, B, hB, hAB⟩ := exists_places (ν := ν) hA hε
    obtain ⟨t, ht⟩ := meet F ε hε
    obtain ⟨m, hm⟩ := far t F ε hε
    have hfar := hm m le_rfl
    have hr : Measurable (F.restrict : (ℤ → ℕ) → F → ℕ) := Finset.measurable_restrict F
    have hSm : MeasurePreserving shift^[m] ν ν := hS.iterate m
    let A₀ : Set (ℤ → ℕ) := F.restrict ⁻¹' B
    have hA₀ : MeasurableSet A₀ := hr hB
    have hAB' : ν.real (A₀ ∆ A) ≤ ε := hAB
    -- the two rows at the time `t`
    let u : ((ℤ → ℕ) × (ℤ → ℕ)) × W → ℤ → ℕ := fun z ↦ G t (z.1.1, z.2)
    let v : ((ℤ → ℕ) × (ℤ → ℕ)) × W → ℤ → ℕ := fun z ↦ G t (z.1.2, z.2)
    have hGt : MeasurePreserving (G t) (ν.prod P) ν := ⟨hG t, hν t⟩
    have hu : MeasurePreserving u ((ν.prod ν).prod P) ν :=
      hGt.comp (measurePreserving_fst.prod (MeasurePreserving.id P))
    have hv : MeasurePreserving v ((ν.prod ν).prod P) ν :=
      hGt.comp (measurePreserving_snd.prod (MeasurePreserving.id P))
    let E : Set (((ℤ → ℕ) × (ℤ → ℕ)) × W) := {z | shift^[m] (u z) ∈ A₀ ∧ v z ∈ A₀ᶜ}
    have hE : MeasurableSet E :=
      ((hSm.measurable.comp hu.measurable) hA₀).inter (hv.measurable hA₀.compl)
    -- `E` is unlikely, because the two rows meet
    have hEle : ((ν.prod ν).prod P).real E ≤ 3 * ε := by
      have hsub : E ⊆ ((shift^[m] ∘ u) ⁻¹' (A₀ ∆ A) ∪ u ⁻¹' (A₀ ∆ A)) ∪
          {z | ∃ i ∈ F, G t (z.1.1, z.2) i ≠ G t (z.1.2, z.2) i} := by
        rintro z ⟨hz1, hz2⟩
        by_contra hz
        simp only [mem_union, not_or, mem_setOf_eq, not_exists, not_and, ne_eq, not_not] at hz
        obtain ⟨⟨hz3, hz4⟩, hz5⟩ := hz
        have h2 : shift^[m] (u z) ∈ A := by
          by_contra h
          exact hz3 (mem_symmDiff.2 (Or.inl ⟨hz1, h⟩))
        have h3 : u z ∈ A := by
          have h4 : u z ∈ shift^[m] ⁻¹' A := h2
          rwa [iterate_shift_preimage hAS] at h4
        have h4 : u z ∈ A₀ := by
          by_contra h
          exact hz4 (mem_symmDiff.2 (Or.inr ⟨h3, h⟩))
        have h5 : F.restrict (u z) = F.restrict (v z) := funext fun i ↦ hz5 i i.2
        refine hz2 ?_
        change F.restrict (v z) ∈ B
        rw [← h5]
        exact h4
      have hD : NullMeasurableSet (A₀ ∆ A) ν := (hA₀.symmDiff hA).nullMeasurableSet
      have h2 : ((ν.prod ν).prod P).real ((shift^[m] ∘ u) ⁻¹' (A₀ ∆ A)) ≤ ε :=
        ((hSm.comp hu).measureReal_preimage hD).trans_le hAB'
      have h3 : ((ν.prod ν).prod P).real (u ⁻¹' (A₀ ∆ A)) ≤ ε :=
        (hu.measureReal_preimage hD).trans_le hAB'
      have h4 := (measureReal_mono (μ := (ν.prod ν).prod P) hsub).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
      linarith
    -- but far places are nearly independent
    let p : (ℤ → ℕ) → ℝ := fun x ↦ P.real {w | shift^[m] (G t (x, w)) ∈ A₀}
    let q : (ℤ → ℕ) → ℝ := fun y ↦ P.real {w | G t (y, w) ∈ A₀ᶜ}
    have hEp : MeasurableSet {a : (ℤ → ℕ) × W | shift^[m] (G t a) ∈ A₀} :=
      (hSm.measurable.comp (hG t)) hA₀
    have hEq : MeasurableSet {a : (ℤ → ℕ) × W | G t a ∈ A₀ᶜ} := hG t hA₀.compl
    have hpm : Measurable p := measurable_real_prodMk hEp
    have hqm : Measurable q := measurable_real_prodMk hEq
    have hp : ∫ x, p x ∂ν = ν.real A₀ :=
      (real_prod_eq_integral hEp).symm.trans
        ((hSm.comp hGt).measureReal_preimage hA₀.nullMeasurableSet)
    have hq : ∫ y, q y ∂ν = 1 - ν.real A₀ :=
      ((real_prod_eq_integral hEq).symm.trans
        (hGt.measureReal_preimage hA₀.compl.nullMeasurableSet)).trans
        (probReal_compl_eq_one_sub hA₀)
    have hp1 : ∀ x, |p x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hq1 : ∀ x, |q x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hpq : Integrable (fun z : (ℤ → ℕ) × (ℤ → ℕ) ↦ p z.1 * q z.2) (ν.prod ν) := by
      refine integrable_of_abs_le (C := 1) ((hpm.comp measurable_fst).mul
        (hqm.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      rw [abs_mul]
      exact mul_le_one₀ (hp1 _) (abs_nonneg _) (hq1 _)
    have hEi : Integrable (fun z ↦ P.real {w | (z, w) ∈ E}) (ν.prod ν) := by
      refine integrable_of_abs_le (C := 1) (measurable_real_prodMk hE).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have hdiff : |((ν.prod ν).prod P).real E - ν.real A₀ * (1 - ν.real A₀)| ≤ ε := by
      rw [real_prod_eq_integral hE, ← hq, ← hp, ← integral_prod_mul p q, ← integral_sub hEi hpq]
      refine abs_integral_le_of_ae ?_
      have h2 := measurePreserving_fst (μ := ν) (ν := ν) |>.quasiMeasurePreserving.ae
        (ae_mem_of_compl_null hνQ)
      have h3 := measurePreserving_snd (μ := ν) (ν := ν) |>.quasiMeasurePreserving.ae
        (ae_mem_of_compl_null hνQ)
      filter_upwards [h2, h3] with z hz1 hz2
      exact hfar z.1 hz1 z.2 hz2 B Bᶜ
    -- together
    have hclose : |ν.real A₀ - ν.real A| ≤ ε :=
      (abs_real_sub_real_le A₀ A).trans hAB'
    have h2 := abs_le.1 hdiff
    have h3 := abs_le.1 hclose
    have h4 : 0 ≤ ν.real A₀ := measureReal_nonneg
    have h5 : ν.real A₀ ≤ 1 := measureReal_le_one
    have h6 : ν.real A * (1 - ν.real A) - ν.real A₀ * (1 - ν.real A₀) =
        (ν.real A - ν.real A₀) * (1 - ν.real A - ν.real A₀) := by ring
    have h7 : (ν.real A - ν.real A₀) * (1 - ν.real A - ν.real A₀) ≤ ε := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      refine (mul_le_mul hclose (abs_le.2 ⟨?_, ?_⟩ : |1 - ν.real A - ν.real A₀| ≤ 1)
        (abs_nonneg _) hε.le).trans_eq (mul_one ε)
      · linarith
      · linarith
    linarith [h2.1]
  refine { toMeasurePreserving := hS, aeconst_set := fun A hA hAS ↦ ?_ }
  rw [eventuallyConst_set', ae_eq_empty, ae_eq_univ]
  rcases mul_eq_zero.1 (key A hA hAS) with h | h
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top ν A)).1 h)
  · refine Or.inr ((measureReal_eq_zero_iff (measure_ne_top ν Aᶜ)).1 ?_)
    rw [probReal_compl_eq_one_sub hA, h]

end GroupApproximation.KExclusion.Equilibrium
