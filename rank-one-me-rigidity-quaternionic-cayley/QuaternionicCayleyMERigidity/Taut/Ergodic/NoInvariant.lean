/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Ergodic.Ergodic

/-!
# A lattice has no invariant probability measure on the boundary

The proof of `NoInvariantProbabilityStatement`.  From a probability measure on `B` that is invariant
under the lattice one gets, by an average over the quotient, a finite measure on `B` that is
invariant under the whole group `G`.  The powers of `a` move every point except `q` to `p`.  So all
the mass outside `q` sits in `p`.  As `G` is transitive, all points have the same mass, and there
are at least three of them; so the measure is zero.
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

section Whole

variable {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  [TopologicalSpace.MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] [MulAction G B]
  [ContinuousSMul G B]

omit [TopologicalSpace.MetrizableSpace B] [MeasurableSpace B] [BorelSpace B] in
theorem NorthSouth.tendsto_pow_smul (N : NorthSouth G B) {b : B} (hb : b ≠ N.q) :
    Tendsto (fun n : ℕ ↦ N.a ^ n • b) atTop (𝓝 N.p) := by
  obtain ⟨u, -, hup, hu⟩ := N.exists_fix_q b hb
  have h := hu.smul (tendsto_const_nhds (x := N.p))
  rw [one_smul] at h
  refine h.congr fun n ↦ ?_
  rw [mul_smul, mul_smul, N.inv_pow_smul_p, hup]

/-- The mass outside `q` is at most the mass of `p`. -/
theorem NorthSouth.measure_compl_le (N : NorthSouth G B) {ρ : Measure B} [IsFiniteMeasure ρ]
    (hρ : ∀ (g : G) (s : Set B), MeasurableSet s → ρ ((fun b ↦ g • b) ⁻¹' s) = ρ s) :
    ρ {N.q}ᶜ ≤ ρ {N.p} := by
  rw [Set.measure_eq_iInf_isOpen {N.p} ρ]
  refine le_iInf₂ fun V hV ↦ le_iInf fun hVo ↦ ?_
  let S : ℕ → Set B := fun k ↦ {b | ∀ n, k ≤ n → N.a ^ n • b ∈ V}
  have hS : Monotone S := fun k k' hk b hb n hn ↦ hb n (hk.trans hn)
  have hcover : ({N.q}ᶜ : Set B) ⊆ ⋃ k, S k := fun b hb ↦ by
    have h := (N.tendsto_pow_smul hb).eventually (hVo.mem_nhds (hV rfl))
    obtain ⟨k, hk⟩ := eventually_atTop.1 h
    exact mem_iUnion.2 ⟨k, hk⟩
  calc ρ {N.q}ᶜ ≤ ρ (⋃ k, S k) := measure_mono hcover
    _ = ⨆ k, ρ (S k) := hS.measure_iUnion
    _ ≤ ρ V := iSup_le fun k ↦ by
      rw [← hρ (N.a ^ k) V hVo.measurableSet]
      exact measure_mono fun b hb ↦ hb k le_rfl

/-- There is no finite measure on `B` that is invariant under the whole group, except `0`. -/
theorem NorthSouth.eq_zero_of_invariant [Infinite B] [MulAction.IsPretransitive G B]
    (N : NorthSouth G B) {ρ : Measure B} [IsFiniteMeasure ρ]
    (hρ : ∀ (g : G) (s : Set B), MeasurableSet s → ρ ((fun b ↦ g • b) ⁻¹' s) = ρ s) :
    ρ univ = 0 := by
  classical
  have hpt : ∀ b : B, ρ {b} = ρ {N.p} := fun b ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G N.p b
    rw [← hρ g {g • N.p} (measurableSet_singleton _)]
    congr 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, smul_left_cancel_iff]
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({N.p, N.q} : Finset B)
  have hb' : b ≠ N.p ∧ b ≠ N.q := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hb
  have h2 : ρ {N.p} + ρ {N.p} ≤ ρ {N.p} := by
    calc ρ {N.p} + ρ {N.p} = ρ {b} + ρ {N.p} := by rw [hpt b]
      _ = ρ ({b} ∪ {N.p}) := (measure_union (disjoint_singleton.2 hb'.1)
          (measurableSet_singleton _)).symm
      _ ≤ ρ {N.q}ᶜ := measure_mono (by
          rintro x (hx | hx)
          · rw [mem_singleton_iff] at hx
            rw [hx]
            exact hb'.2
          · rw [mem_singleton_iff] at hx
            rw [hx]
            exact N.ne)
      _ ≤ ρ {N.p} := N.measure_compl_le hρ
  have h0 : ρ {N.p} = 0 := by
    by_contra h
    exact absurd h2 (not_le.2 (ENNReal.lt_add_right (measure_ne_top ρ _) h))
  have hq : ρ {N.q}ᶜ = 0 := le_antisymm ((N.measure_compl_le hρ).trans h0.le) (zero_le)
  rw [← union_compl_self {N.q}]
  exact measure_union_null (by rw [hpt, h0]) hq

end Whole

/-- **A lattice has no invariant probability measure on the boundary.** -/
theorem noInvariantProbabilityStatement : NoInvariantProbabilityStatement := by
  intro G B Γ₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ D N hD hDfin κ hκ hinv
  have := isMulRightInvariant_of_fundamentalDomain hD hDfin
  have hsmul : ∀ (l : Γ₁) (b : B), l • b = (l • (1 : G)) • b := fun l b ↦ (smul_one_smul G l b).symm
  have hB : MeasurableConstSMul Γ₁ B := ⟨fun l ↦ by
    have h : (fun b : B ↦ l • b) = fun b ↦ (l • (1 : G)) • b := funext (hsmul l)
    change Measurable fun b : B ↦ l • b
    rw [h]
    exact (continuous_const_smul _).measurable⟩
  have hκinv : SMulInvariantMeasure Γ₁ B κ := ⟨fun l s hs ↦ by
    rw [← Measure.map_apply (measurable_const_smul l) hs, hinv l]⟩
  have := measurableConstSMul_prod G Γ₁ B
  have := smulInvariantMeasure_prod Γ₁ μ κ
  have hF : IsFundamentalDomain Γ₁ (Prod.fst ⁻¹' D : Set (G × B)) (μ.prod κ) :=
    hD.preimage_of_equiv Measure.quasiMeasurePreserving_fst (e := id) Function.bijective_id
      fun _ _ ↦ rfl
  have hFm : μ.prod κ (Prod.fst ⁻¹' D) = μ D := by
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  -- the average of the measure over the quotient
  let f : G × B → B := fun x ↦ x.1⁻¹ • x.2
  have hf : Measurable f := (continuous_fst.inv.smul continuous_snd).measurable
  let ρ : Measure B := ((μ.prod κ).restrict (Prod.fst ⁻¹' D)).map f
  have hρ : ∀ s : Set B, MeasurableSet s → ρ s = μ.prod κ (f ⁻¹' s ∩ Prod.fst ⁻¹' D) :=
    fun s hs ↦ by rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs)]
  have hρfin : IsFiniteMeasure ρ := ⟨by
    rw [hρ _ MeasurableSet.univ, preimage_univ, univ_inter, hFm]
    exact hDfin.lt_top⟩
  have hρinv : ∀ (g : G) (s : Set B), MeasurableSet s → ρ ((fun b ↦ g • b) ⁻¹' s) = ρ s := by
    intro g s hs
    have hs' : MeasurableSet ((fun b : B ↦ g • b) ⁻¹' s) := (continuous_const_smul g).measurable hs
    rw [hρ _ hs', hρ _ hs, ← measure_rtr_inter hF (hf hs) (fun l x ↦ ?_) g⁻¹]
    · congr 2
      ext x
      simp only [f, rtr, mem_preimage, mul_inv_rev, inv_inv, mul_smul]
    · have h : f (l • x) = f x := by
        change (l • x.1)⁻¹ • l • x.2 = x.1⁻¹ • x.2
        rw [smul_eq_smul_one_mul l x.1, hsmul l x.2, mul_inv_rev, mul_smul, inv_smul_smul]
      rw [mem_preimage, mem_preimage, h]
  have h0 := N.eq_zero_of_invariant hρinv
  rw [hρ _ MeasurableSet.univ, preimage_univ, univ_inter, hFm] at h0
  have := smulInvariantMeasure_of_tower Γ₁ μ
  have := measurableConstSMul_of_tower G Γ₁
  exact hD.measure_ne_zero (NeZero.ne μ) h0

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
