/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Restrict

/-!
# The cost of an action of an amalgamated product

Let `Γ` be the amalgamated product of two groups `A` and `B` over an infinite group `J`, and let finitely
many elements of `A` and `B` generate `Γ`. `relative_cost`: if a graph `E` generates the orbits of a free
action of `Γ` that preserves a finite measure, then there is a graph `F` in the orbits of `A` that
generates them together with `J`, with

`cost F + μ X ≤ cost E + ε`.

This is Proposition 4.1 of OpenAI, *A group without fixed price* (2026). For amenable `J` the cost of an
amalgamated product is computed in D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent.
Math. 139 (2000), Théorèmes IV.15 and VI.7.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory Monoid
open scoped ENNReal

/-! ### The normal form theorem as an amalgam of relations -/

section Pushout

variable {K : Bool → Type*} [∀ i, Group (K i)] {H : Type*} [Group H] {φ : ∀ i, H →* K i}
  {Z : Type*} [MulAction (PushoutI φ) Z]

theorem exists_word_of_alt {i : Bool} {z : Z} {g : PushoutI φ}
    (h : Alt (fun i (_ : Z) g => g ∈ (PushoutI.of (φ := φ) i).range)
      (fun _ g => g ∈ (PushoutI.base φ).range) i z g) :
    ∃ w : CoprodI.Word K, PushoutI.Reduced φ w ∧ w.fstIdx = some i ∧
      PushoutI.ofCoprodI w.prod = g := by
  have key : ∀ (i : Bool) (m : K i), PushoutI.of (φ := φ) i m ∉ (PushoutI.base φ).range →
      m ∉ (φ i).range ∧ m ≠ 1 := by
    intro i m h
    have h1 : m ∉ (φ i).range := by
      rintro ⟨y, rfl⟩
      exact h ⟨y, (PushoutI.of_apply_eq_base φ i y).symm⟩
    exact ⟨h1, fun h2 => h1 (h2 ▸ one_mem _)⟩
  induction h with
  | @single i z g h1 h2 =>
    obtain ⟨m, rfl⟩ := h1
    obtain ⟨h3, h4⟩ := key i m h2
    have h5 : (CoprodI.Word.empty : CoprodI.Word K).fstIdx ≠ some i := by
      simp [CoprodI.Word.fstIdx, CoprodI.Word.empty]
    refine ⟨CoprodI.Word.cons m CoprodI.Word.empty h5 h4, ?_, CoprodI.Word.fstIdx_cons _ _ _ _, ?_⟩
    · intro a ha
      have h6 : a = ⟨i, m⟩ := List.mem_singleton.1 ha
      rw [h6]
      exact h3
    · rw [CoprodI.Word.prod_cons, CoprodI.Word.prod_empty, mul_one, PushoutI.ofCoprodI_of]
  | @cons i z g h _ h2 h3 ih =>
    obtain ⟨w, hw, hwi, rfl⟩ := ih
    obtain ⟨m, rfl⟩ := h2
    obtain ⟨h4, h5⟩ := key i m h3
    have h6 : w.fstIdx ≠ some i := by
      rw [hwi]
      cases i <;> simp
    refine ⟨CoprodI.Word.cons m w h6 h5, ?_, CoprodI.Word.fstIdx_cons _ _ _ _, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact h4
      · exact hw a ha
    · rw [CoprodI.Word.prod_cons, map_mul, PushoutI.ofCoprodI_of]

theorem isAmalgam_pushout (hφ : ∀ i, Function.Injective (φ i)) :
    IsAmalgam (fun i (_ : Z) g => g ∈ (PushoutI.of (φ := φ) i).range)
      (fun _ g => g ∈ (PushoutI.base φ).range) where
  subrel i := ⟨fun _ => one_mem _, fun h1 h2 => mul_mem h2 h1, fun h => inv_mem h⟩
  subrel₀ := ⟨fun _ => one_mem _, fun h1 h2 => mul_mem h2 h1, fun h => inv_mem h⟩
  le i z g := by
    rintro ⟨y, rfl⟩
    exact ⟨φ i y, PushoutI.of_apply_eq_base φ i y⟩
  inter z g h1 h2 := by
    rw [← PushoutI.inf_of_range_eq_base_range hφ (i := true) (j := false) Bool.false_ne_true.symm]
    exact ⟨h1, h2⟩
  alt i z g h := by
    obtain ⟨w, hw, hwi, rfl⟩ := exists_word_of_alt h
    intro h1
    rw [hw.eq_empty_of_mem_range hφ h1] at hwi
    simp [CoprodI.Word.fstIdx, CoprodI.Word.empty] at hwi

end Pushout

/-! ### Relations that contain generators -/

section Closure

variable {G Z : Type*} [Group G] [MulAction G Z]

/-- A relation that contains the steps of generators contains all steps. -/
theorem IsSubrel.of_closure {Q : Z → G → Prop} (hQ : IsSubrel Q) {S : Set G}
    (hS : ∀ s ∈ S, ∀ z, Q z s) {g : G} (hg : g ∈ Subgroup.closure S) : ∀ z, Q z g := by
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact hQ.one
  | mul x y _ _ hx hy => exact fun z => hQ.mul (hy z) (hx _)
  | inv x _ hx =>
    intro z
    have h := hQ.inv (hx (x⁻¹ • z))
    rwa [smul_inv_smul] at h

end Closure

/-! ### The inequality -/

section Cost

variable {K : Bool → Type*} [∀ i, Group (K i)] {H : Type*} [Group H] {φ : ∀ i, H →* K i}
  [Countable (PushoutI φ)]

theorem relative_cost_free {Z : Type*} [MulAction (PushoutI φ) Z] [MeasurableSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] (hF : IsFreeSpace (PushoutI φ) μ)
    (hφ : ∀ i, Function.Injective (φ i)) [Infinite H] {ι : Type*} [Finite ι]
    (l : ι → Bool × PushoutI φ) (hl : ∀ n, (l n).2 ∈ (PushoutI.of (φ := φ) (l n).1).range)
    (hgen : Subgroup.closure (Set.range fun n => (l n).2) = ⊤) {E : Z → PushoutI φ → Prop}
    (hE : ∀ g, Meas fun z => E z g) (hEg : ∀ z g, Gen E z g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Z → PushoutI φ → Prop, (∀ g, Meas fun z => F z g) ∧
      (∀ z g, F z g → g ∈ (PushoutI.of (φ := φ) true).range) ∧
      (∀ z, ∀ g ∈ (PushoutI.of (φ := φ) true).range,
        Gen (join (fun _ g => g ∈ (PushoutI.base φ).range) F) z g) ∧
      wordCost μ F + μ Set.univ ≤ wordCost μ E + ε := by
  have hP := isAmalgam_pushout (Z := Z) hφ
  have hall : ∀ {Q : Z → PushoutI φ → Prop}, IsSubrel Q → (∀ n z, Q z (l n).2) → ∀ z g, Q z g := by
    intro Q hQ h z g
    refine hQ.of_closure (S := Set.range fun n => (l n).2) ?_ (by rw [hgen]; trivial) z
    rintro _ ⟨n, rfl⟩ z
    exact h n z
  obtain ⟨F, hFm, hFP, hFg, hFc⟩ := deploy_graph (A := fun _ _ => True) hF hP
    (fun g => meas_const _) (fun _ => meas_const _) l (fun n _ _ => hl n) hE
    (fun z g _ => hall (isSubrel_gen _) (fun n z => Gen.edge ⟨n, trivial, rfl⟩) z g)
    (fun n z _ => hEg z _) hε
  -- the supplied relation has only infinite classes
  have hk : kappa μ (fun z g => g ∈ (PushoutI.base φ).range ∧ Gen E z g) = 0 := by
    have h1 : ∀ z : Z, (size (fun z g => g ∈ (PushoutI.base φ).range ∧ Gen E z g) z)⁻¹ = 0 := by
      intro z
      have h2 : ({g | g ∈ (PushoutI.base φ).range ∧ Gen E z g} : Set (PushoutI φ)).Infinite := by
        refine (Set.infinite_range_of_injective (PushoutI.base_injective hφ)).mono ?_
        rintro _ ⟨y, rfl⟩
        exact ⟨⟨y, rfl⟩, hEg z _⟩
      rw [size, Set.encard_eq_top_iff.2 h2, ENat.toENNReal_top, ENNReal.inv_top]
    rw [kappa, lintegral_congr h1, lintegral_zero]
  rw [hk, add_zero] at hFc
  have hU : ∀ i, IsSubrel (Gen (join (fun (_ : Z) g => g ∈ (PushoutI.base φ).range) (F i))) :=
    fun i => isSubrel_gen _
  refine ⟨F true, hFm true, hFP true, fun z g hg => ?_, ?_⟩
  · refine hP.mem_factor
      (U := fun i => Gen (join (fun (_ : Z) g => g ∈ (PushoutI.base φ).range) (F i)))
      (U₀ := fun _ g => g ∈ (PushoutI.base φ).range) (i := true) ?_ hU hP.subrel₀
      (fun i z g h => Gen.edge (Or.inl h)) (fun _ _ h => h) (fun _ _ _ _ h => h) ?_ hg
    · exact fun i z g h => Gen.le (hP.subrel i)
        (fun z g h => h.elim (hP.le i z g) (hFP i z g)) h
    · refine hall (isSubrel_gen _) (fun n z => ?_) z g
      refine Gen.le (isSubrel_gen _) ?_ (hFg n z trivial)
      rintro z g (h | ⟨i, h⟩)
      · exact Gen.edge ⟨true, Gen.edge (Or.inl h)⟩
      · exact Gen.edge ⟨i, Gen.edge (Or.inr h)⟩
  · exact (add_le_add le_self_add le_rfl).trans hFc

/-- **The cost of an action of an amalgamated product.** Proposition 4.1 of OpenAI, *A group without
fixed price*. -/
theorem relative_cost {X : Type*} [MulAction (PushoutI φ) X] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : Invariant (PushoutI φ) μ) {r : X → ℝ} (hr : Measurable r)
    (hr' : Function.Injective r) (hfree : ∀ᵐ x ∂μ, ∀ g : PushoutI φ, g • x = x → g = 1)
    (hφ : ∀ i, Function.Injective (φ i)) [Infinite H] {ι : Type*} [Finite ι]
    (l : ι → Bool × PushoutI φ) (hl : ∀ n, (l n).2 ∈ (PushoutI.of (φ := φ) (l n).1).range)
    (hgen : Subgroup.closure (Set.range fun n => (l n).2) = ⊤) {E : X → PushoutI φ → Prop}
    (hE : ∀ g, Meas fun x => E x g) (hEg : ∀ᵐ x ∂μ, ∀ g, Gen E x g) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : X → PushoutI φ → Prop, (∀ g, Meas fun x => F x g) ∧
      (∀ x g, F x g → g ∈ (PushoutI.of (φ := φ) true).range) ∧
      (∀ᵐ x ∂μ, ∀ g ∈ (PushoutI.of (φ := φ) true).range,
        Gen (join (fun _ g => g ∈ (PushoutI.base φ).range) F) x g) ∧
      wordCost μ F + μ Set.univ ≤ wordCost μ E + ε := by
  obtain ⟨Y, hY, hY0, hYq⟩ := exists_good_set hμ (hfree.and hEg)
  have := isFiniteMeasure_restrictTo (μ := μ) hY
  have hF := IsFreeSpace.restrict hμ hY (fun x hx => (hYq x hx).1) hr hr'
  obtain ⟨F, hFm, hFA, hFg, hFc⟩ := relative_cost_free hF hφ l hl hgen
    (E := fun y g => E y.1 g) (fun g => (hE g).comp measurable_subtypeVal)
    (fun y g => (gen_restrict y g).2 ((hYq y.1 y.2).2 g)) hε
  -- the graph on the whole space
  let F' : X → PushoutI φ → Prop := fun x g => ∃ h : x ∈ Y, F ⟨x, h⟩ g
  have hF' : (fun (y : Y) g => F' y.1 g) = F := by
    funext y g
    exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩
  refine ⟨F', fun g => ?_, fun x g ⟨_, h⟩ => hFA _ g h, ?_, ?_⟩
  · refine meas_iff_measurableSet.2 ?_
    have e : {x | F' x g} = Subtype.val '' {y : Y | F y g} := by
      ext x
      exact ⟨fun ⟨h, h1⟩ => ⟨⟨x, h⟩, h1, rfl⟩, by
        rintro ⟨y, h1, rfl⟩
        exact ⟨y.2, h1⟩⟩
    rw [e]
    exact (MeasurableEmbedding.subtypeVal hY).measurableSet_image.2 (hFm g).measurableSet
  · have h1 : ∀ᵐ x ∂μ, x ∈ (Y : Set X) := mem_ae_iff.2 hY0
    filter_upwards [h1] with x hx g hg
    have h2 := hFg ⟨x, hx⟩ g hg
    rw [← hF'] at h2
    exact (gen_restrict (E := join (fun _ g => g ∈ (PushoutI.base φ).range) F')
      (⟨x, hx⟩ : Y) g).1 h2
  · rw [← hF', wordCost_restrict hY hY0 F', wordCost_restrict hY hY0 E, restrictTo_univ hY hY0] at hFc
    exact hFc

end Cost

end TreeableNotStronglyTreeable
