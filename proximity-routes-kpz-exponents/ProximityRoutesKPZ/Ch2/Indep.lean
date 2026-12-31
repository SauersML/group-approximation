/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Independence
public import ProximityRoutesKPZ.Law

/-!
# Chapter 2: products of local functions

Functions of the points of disjoint regions are independent, and Hölder's inequality over residue
classes bounds the mean of a product of local functions of which only those in one class are
independent.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ω : Ω → Set ℂ}

/-- A measurable function of the configuration which only looks into `U` is a function of the
numbers of points in subsets of `U`. -/
lemma factor_local (h : IsPoissonProcess P ω) {U : Set ℂ} (hU : MeasurableSet U)
    {F : Set ℂ → ℝ≥0∞} (hF : Measurable fun W : Law.Config => F W.1)
    (hloc : ∀ V : Set ℂ, F (V ∩ U) = F V) :
    ∃ g : (Inside U → ℕ) → ℝ≥0∞, Measurable g ∧
      (fun a => F (ω a)) = g ∘ fun a (A : Inside U) => (ω a ∩ A.1).ncard := by
  obtain ⟨g, hg, e⟩ := Measurable.exists_eq_measurable_comp (f := Law.counts) hF
  set Φ : (Inside U → ℕ) → Inside (univ : Set ℂ) → ℕ := fun m A =>
    m ⟨A.1 ∩ U, A.2.1.inter hU, A.2.2.1.subset inter_subset_left, inter_subset_right⟩ with hΦ
  have hΦm : Measurable Φ := Measurable.of_eval fun A => measurable_pi_apply _
  refine ⟨g ∘ Φ, hg.comp hΦm, funext fun a => ?_⟩
  set W : Law.Config := ⟨ω a ∩ U, fun R =>
    (h.locallyFinite a R).subset (inter_subset_inter_left _ inter_subset_left)⟩ with hW
  have e2 : Law.counts W = Φ fun A : Inside U => (ω a ∩ A.1).ncard := by
    funext A
    change (ω a ∩ U ∩ A.1).ncard = (ω a ∩ (A.1 ∩ U)).ncard
    rw [inter_assoc, inter_comm U]
  have := congrFun e W
  simp only [Function.comp_apply] at this ⊢
  rw [← hloc (ω a), ← e2]
  exact this

/-- **Functions which look into disjoint regions are independent**: the mean of the product is the
product of the means. -/
lemma lintegral_prod_local (h : IsPoissonProcess P ω) {ι : Type*} (s : Finset ι)
    (U : ι → Set ℂ) (hU : ∀ i, MeasurableSet (U i)) (hd : (s : Set ι).Pairwise
      (Function.onFun Disjoint U))
    (F : ι → Set ℂ → ℝ≥0∞) (hF : ∀ i ∈ s, Measurable fun W : Law.Config => F i W.1)
    (hloc : ∀ i ∈ s, ∀ V : Set ℂ, F i (V ∩ U i) = F i V) :
    ∫⁻ a, ∏ i ∈ s, F i (ω a) ∂P = ∏ i ∈ s, ∫⁻ a, F i (ω a) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hjm := Finset.mem_insert_self j s
    have hsm : ∀ i ∈ s, i ∈ insert j s := fun i hi => Finset.mem_insert_of_mem hi
    set G : Set ℂ → ℝ≥0∞ := fun V => ∏ i ∈ s, F i V with hG
    have hGm : Measurable fun W : Law.Config => G W.1 :=
      Finset.measurable_prod s fun i hi => hF i (hsm i hi)
    have hGloc : ∀ V : Set ℂ, G (V ∩ (U j)ᶜ) = G V := by
      intro V
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      have sub : U i ⊆ (U j)ᶜ :=
        (hd (Finset.mem_coe.2 (hsm i hi)) (Finset.mem_coe.2 hjm) hij).subset_compl_right
      rw [← hloc i (hsm i hi), inter_assoc, inter_eq_right.2 sub, hloc i (hsm i hi)]
    obtain ⟨f, hf, e1⟩ := factor_local h (hU j) (hF j hjm) (hloc j hjm)
    obtain ⟨g, hg, e2⟩ := factor_local h (hU j).compl hGm hGloc
    have hind : IndepFun (fun a => F j (ω a)) (fun a => G (ω a)) P := by
      rw [e1, e2]
      exact (h.indepFun_counts (U j)).comp hf hg
    have m1 : Measurable fun a => F j (ω a) := (hF j hjm).comp (Law.measurable_conf h)
    have m2 : Measurable fun a => G (ω a) := hGm.comp (Law.measurable_conf h)
    simp only [Finset.prod_insert hj]
    rw [← ih (hd.mono (by simp)) (fun i hi => hF i (hsm i hi)) (fun i hi => hloc i (hsm i hi))]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun m1 m2 hind

/-- **Hölder over residue classes.** -/
theorem lintegral_prod_classes (h : IsPoissonProcess P ω) {k b : ℕ} (hb : 0 < b)
    (U : ℕ → Set ℂ) (hU : ∀ i, MeasurableSet (U i))
    (hd : ∀ i < k, ∀ j < k, i ≠ j → i % b = j % b → Disjoint (U i) (U j))
    (F : ℕ → Set ℂ → ℝ≥0∞) (hF : ∀ i < k, Measurable fun W : Law.Config => F i W.1)
    (hloc : ∀ i < k, ∀ V : Set ℂ, F i (V ∩ U i) = F i V) :
    ∫⁻ a, ∏ i ∈ Finset.range k, F i (ω a) ∂P
      ≤ ∏ i ∈ Finset.range k, (∫⁻ a, F i (ω a) ^ (b : ℝ) ∂P) ^ (1 / b : ℝ) := by
  classical
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  set c : ℕ → Finset ℕ := fun r => (Finset.range k).filter fun i => i % b = r with hc
  have maps : ∀ i ∈ Finset.range k, i % b ∈ Finset.range b := fun i _ =>
    Finset.mem_range.2 (Nat.mod_lt _ hb)
  have split : ∀ f : ℕ → ℝ≥0∞, ∏ i ∈ Finset.range k, f i = ∏ r ∈ Finset.range b, ∏ i ∈ c r, f i :=
    fun f => (Finset.prod_fiberwise_of_maps_to maps f).symm
  have mem : ∀ r, ∀ i ∈ c r, i < k := fun r i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  set G : ℕ → Ω → ℝ≥0∞ := fun r a => ∏ i ∈ c r, F i (ω a) ^ (b : ℝ) with hG
  have hGm : ∀ r ∈ Finset.range b, AEMeasurable (G r) P := fun r _ =>
    (Finset.measurable_prod _ fun i hi =>
      ((hF i (mem r i hi)).comp (Law.measurable_conf h)).pow_const _).aemeasurable
  have h1 := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.range b) (f := G) hGm
    (p := fun _ => (1 / b : ℝ)) (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp) (fun _ _ => by positivity)
  have e1 : ∀ a, ∏ r ∈ Finset.range b, G r a ^ (1 / b : ℝ)
      = ∏ i ∈ Finset.range k, F i (ω a) := by
    intro a
    rw [split fun i => F i (ω a)]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [hG]
    rw [ENNReal.prod_rpow_of_nonneg (by positivity)] at *
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hb0.ne', ENNReal.rpow_one]
  have e2 : ∀ r, ∫⁻ a, G r a ∂P = ∏ i ∈ c r, ∫⁻ a, F i (ω a) ^ (b : ℝ) ∂P := by
    intro r
    refine lintegral_prod_local h (c r) U hU (fun i hi j hj hij => ?_)
      (fun i V => F i V ^ (b : ℝ)) (fun i hi => (hF i (mem r i hi)).pow_const _)
      (fun i hi V => by rw [hloc i (mem r i hi)])
    have hi' := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
    exact hd i (mem r i hi) j (mem r j hj) hij (hi'.2.trans hj'.2.symm)
  rw [lintegral_congr e1] at h1
  refine h1.trans_eq ?_
  rw [split fun i => (∫⁻ a, F i (ω a) ^ (b : ℝ) ∂P) ^ (1 / b : ℝ)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [e2, ENNReal.prod_rpow_of_nonneg (by positivity)]

end Ch2
end ProximityRoutesKPZ
