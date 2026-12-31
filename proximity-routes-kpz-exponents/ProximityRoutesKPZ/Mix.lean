/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Law
public import ProximityRoutesKPZ.Independence

/-!
# Taking the points inside a region from one sample and outside from another

The result is again a Poisson process.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory

namespace ProximityRoutesKPZ
namespace Law

universe u

/-- The points of `V` in `U` and the points of `W` outside `U`. -/
def mix (U V W : Set ℂ) : Set ℂ := V ∩ U ∪ W \ U

lemma mix_self (U V : Set ℂ) : mix U V V = V := inter_union_sdiff V U

lemma mem_mix_of_notMem {U V W : Set ℂ} {v : ℂ} (hv : v ∉ U) : v ∈ mix U V W ↔ v ∈ W := by
  simp [mix, hv]

lemma mix_inter_of_subset {U V W A : Set ℂ} (hA : A ⊆ U) : mix U V W ∩ A = V ∩ A := by
  ext v
  by_cases va : v ∈ A
  · have := hA va
    simp [mix, va, this]
  · simp [va]

lemma mix_inter_of_disjoint {U V W A : Set ℂ} (hA : Disjoint A U) : mix U V W ∩ A = W ∩ A := by
  ext v
  by_cases va : v ∈ A
  · have := disjoint_left.1 hA va
    simp [mix, va, this]
  · simp [va]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

lemma finite_mix (h : IsPoissonProcess P ω) (U : Set ℂ) (a b : Ω) (R : ℝ) :
    (mix U (ω a) (ω b) ∩ closedBall 0 R).Finite := by
  refine ((h.locallyFinite a R).union (h.locallyFinite b R)).subset ?_
  rintro v ⟨⟨h1, -⟩ | ⟨h1, -⟩, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

lemma ncard_mix (h : IsPoissonProcess P ω) (U : Set ℂ) (a b : Ω) {A : Set ℂ}
    (hA : Bornology.IsBounded A) :
    (mix U (ω a) (ω b) ∩ A).ncard = (ω a ∩ (A ∩ U)).ncard + (ω b ∩ (A \ U)).ncard := by
  have e : mix U (ω a) (ω b) ∩ A = ω a ∩ (A ∩ U) ∪ ω b ∩ (A \ U) := by
    ext v
    simp only [mix, mem_inter_iff, mem_union, mem_sdiff]
    tauto
  rw [e]
  refine ncard_union_eq (disjoint_left.2 fun v h1 h2 => h2.2.2 h1.2.2) ?_ ?_
  · exact h.finite_inter a (hA.subset inter_subset_left)
  · exact h.finite_inter b (hA.subset sdiff_subset)

/-- **Mixing two independent samples gives a Poisson process.** -/
theorem isPoisson_mix [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {U : Set ℂ}
    (hU : MeasurableSet U) :
    IsPoissonProcess (P.prod P) fun p => mix U (ω p.1) (ω p.2) := by
  have count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A →
      Measurable fun p : Ω × Ω => (mix U (ω p.1) (ω p.2) ∩ A).ncard := by
    intro A hA hAb
    have e : (fun p : Ω × Ω => (mix U (ω p.1) (ω p.2) ∩ A).ncard)
        = fun p => (ω p.1 ∩ (A ∩ U)).ncard + (ω p.2 ∩ (A \ U)).ncard := by
      funext p
      exact ncard_mix h U p.1 p.2 hAb
    rw [e]
    exact ((h.measurable_count _ (hA.inter hU) (hAb.subset inter_subset_left)).comp
      measurable_fst).add ((h.measurable_count _ (hA.diff hU)
        (hAb.subset sdiff_subset)).comp measurable_snd)
  refine ⟨fun p R => finite_mix h U p.1 p.2 R, count, fun n A hA hAb hd k => ?_⟩
  rw [← h.law n A hA hAb hd k]
  -- the joint numbers have the same law
  set X : Ω → Fin n → ℕ := fun a i => (ω a ∩ (A i ∩ U)).ncard with hX
  set Y : Ω → Fin n → ℕ := fun a i => (ω a ∩ (A i \ U)).ncard with hY
  have Xm : Measurable X := Measurable.of_eval fun i =>
    h.measurable_count _ ((hA i).inter hU) ((hAb i).subset inter_subset_left)
  have Ym : Measurable Y := Measurable.of_eval fun i =>
    h.measurable_count _ ((hA i).diff hU) ((hAb i).subset sdiff_subset)
  have ind : IndepFun X Y P := h.indepFun_fin U (fun i => A i ∩ U) (fun i => A i \ U)
    (fun i => ⟨(hA i).inter hU, (hAb i).subset inter_subset_left, inter_subset_right⟩)
    (fun i => ⟨(hA i).diff hU, (hAb i).subset sdiff_subset, fun v hv => hv.2⟩)
  set S : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {t | ∀ i, t.1 i + t.2 i = k i} with hS
  have Sm : MeasurableSet S := (to_countable S).measurableSet
  have e1 : {p : Ω × Ω | ∀ j, (mix U (ω p.1) (ω p.2) ∩ A j).ncard = k j}
      = Prod.map X Y ⁻¹' S := by
    ext p
    exact forall_congr' fun j => by rw [ncard_mix h U p.1 p.2 (hAb j)]; rfl
  have e2 : {a | ∀ j, (ω a ∩ A j).ncard = k j} = (fun a => (X a, Y a)) ⁻¹' S := by
    ext a
    refine forall_congr' fun j => ?_
    have := ncard_mix h U a a (hAb j)
    rw [mix_self] at this
    change (ω a ∩ A j).ncard = k j ↔ (ω a ∩ (A j ∩ U)).ncard + (ω a ∩ (A j \ U)).ncard = k j
    rw [this]
  rw [e1, e2, ← Measure.map_apply (Xm.prodMap Ym) Sm, ← Measure.map_apply (Xm.prodMk Ym) Sm,
    ← Measure.map_prod_map _ _ Xm Ym,
    (indepFun_iff_map_prod_eq_prod_map_map Xm.aemeasurable Ym.aemeasurable).1 ind]

end Law
end ProximityRoutesKPZ
