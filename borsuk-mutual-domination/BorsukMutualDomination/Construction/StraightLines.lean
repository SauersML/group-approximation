/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Basic

/-!
# Straight lines in convex sets, and points of a complex

* `homotopic_of_segment`: two maps into a set `A` of a normed space are homotopic if the segments
  between their values stay in `A`.
* `nonempty_homotopyEquiv_of_retract`: let `F` embed a compact space `P` in a set `A` of a normed
  space, and let `Φ` map `A` to the image of `F`.  If the segment from `z` to `Φ z` stays in `A`,
  and stays in the image of `F` if `z` is there, then `F` is a homotopy equivalence from `P` to `A`.
* `normalize_mem_space`: a nonnegative function, not zero, that is positive on a face only becomes a
  point of the complex when it is divided by its largest value.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap
open scoped unitInterval

noncomputable section

/-! ## Straight lines -/

section Segment

theorem segment_mem_of_convex {T : Type*} [AddCommGroup T] [Module ℝ T] {Q : Set T}
    (hQ : Convex ℝ Q) {x y : T} (hx : x ∈ Q) (hy : y ∈ Q) (τ : I) :
    (1 - (τ : ℝ)) • x + (τ : ℝ) • y ∈ Q :=
  hQ hx hy (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel 1 (τ : ℝ))

variable {X T : Type*} [TopologicalSpace X] [NormedAddCommGroup T] [NormedSpace ℝ T] {A : Set T}

/-- Two maps into `A` are homotopic if the segments between their values stay in `A`. -/
theorem homotopic_of_segment (f g : C(X, A))
    (h : ∀ (x : X) (τ : I), (1 - (τ : ℝ)) • (f x : T) + (τ : ℝ) • (g x : T) ∈ A) :
    f.Homotopic g :=
  ⟨{ toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (f p.2 : T) + (p.1 : ℝ) • (g p.2 : T), h p.2 p.1⟩
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     map_zero_left := fun x ↦ Subtype.ext (by
      change (1 - ((0 : I) : ℝ)) • (f x : T) + ((0 : I) : ℝ) • (g x : T) = f x
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero])
     map_one_left := fun x ↦ Subtype.ext (by
      change (1 - ((1 : I) : ℝ)) • (f x : T) + ((1 : I) : ℝ) • (g x : T) = g x
      rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]) }⟩

/-- A compact space embedded in `A` is homotopy equivalent to `A` if straight lines retract `A` onto
its image and keep the image in itself. -/
theorem nonempty_homotopyEquiv_of_retract {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (F : C(P, T)) (hF : Function.Injective F) (hFA : ∀ p, F p ∈ A) (Φ : C(T, T))
    (h1 : ∀ z ∈ A, Φ z ∈ Set.range F)
    (h2 : ∀ z ∈ A, ∀ τ : I, (1 - (τ : ℝ)) • z + (τ : ℝ) • Φ z ∈ A)
    (h3 : ∀ (p : P) (τ : I), (1 - (τ : ℝ)) • F p + (τ : ℝ) • Φ (F p) ∈ Set.range F) :
    Nonempty (P ≃ₕ A) := by
  let E : P ≃ₜ Set.range F := (F.continuous.isClosedEmbedding hF).isEmbedding.toHomeomorph
  have hE : ∀ y : Set.range F, F (E.symm y) = y := fun y ↦
    congrArg Subtype.val (E.apply_symm_apply y)
  let i : C(P, A) := ⟨fun p ↦ ⟨F p, hFA p⟩, F.continuous.subtype_mk _⟩
  let G : C(A, P) := ⟨fun z ↦ E.symm ⟨Φ z, h1 z z.2⟩,
    E.symm.continuous.comp ((Φ.continuous.comp continuous_subtypeVal).subtype_mk _)⟩
  have hG : ∀ z : A, F (G z) = Φ z := fun z ↦ hE ⟨Φ z, h1 z z.2⟩
  have hl : (ContinuousMap.id P).Homotopic (G.comp i) :=
    ⟨{ toFun := fun q ↦ E.symm ⟨(1 - (q.1 : ℝ)) • F q.2 + (q.1 : ℝ) • Φ (F q.2), h3 q.2 q.1⟩
       continuous_toFun := E.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
       map_zero_left := fun p ↦ hF ((hE _).trans (by
        change (1 - ((0 : I) : ℝ)) • F p + ((0 : I) : ℝ) • Φ (F p) = F p
        rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]))
       map_one_left := fun p ↦ hF ((hE _).trans (by
        refine Eq.trans ?_ (hG (i p)).symm
        change (1 - ((1 : I) : ℝ)) • F p + ((1 : I) : ℝ) • Φ (F p) = Φ (F p)
        rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add])) }⟩
  have hr : (ContinuousMap.id A).Homotopic (i.comp G) := by
    refine homotopic_of_segment _ _ fun z τ ↦ ?_
    change (1 - (τ : ℝ)) • (z : T) + (τ : ℝ) • F (G z) ∈ A
    rw [hG]
    exact h2 z z.2 τ
  exact ⟨⟨i, G, hl.symm, hr.symm⟩⟩

end Segment

/-! ## Points of a simplicial complex -/

section Space

variable {V : Type} [Fintype V] {L : FinComplex V}

theorem norm_eq_one_of_mem_space {y : V → ℝ} (hy : y ∈ L.space) : ‖y‖ = 1 := by
  obtain ⟨h0, ⟨v, hv⟩, -⟩ := hy
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (h0 w).1]
    exact (h0 w).2
  · calc (1 : ℝ) = y v := hv.symm
      _ ≤ ‖y v‖ := le_abs_self _
      _ ≤ ‖y‖ := norm_le_pi_norm y v

/-- A nonnegative function, not zero, that is supported on a face becomes a point of the complex
when it is divided by its largest value. -/
theorem normalize_mem_space {s : Finset V} (hs : s ∈ L.faces) {y : V → ℝ} (h0 : ∀ v, 0 ≤ y v)
    (hy : y ≠ 0) (hsupp : ∀ v, 0 < y v → v ∈ s) : ‖y‖⁻¹ • y ∈ L.space := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hle : ∀ v, y v ≤ ‖y‖ := fun v ↦ (le_abs_self _).trans (norm_le_pi_norm y v)
  obtain ⟨v₁, -⟩ := Function.ne_iff.mp hy
  have : Nonempty V := ⟨v₁⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_max y
  have hv : ‖y‖ = y v₀ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (h0 v₀)).mpr fun v ↦ ?_) (hle v₀)
    rw [Real.norm_of_nonneg (h0 v)]
    exact hv₀ v
  have hinv : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  refine ⟨fun v ↦ ⟨mul_nonneg hinv.le (h0 v), ?_⟩, ⟨v₀, ?_⟩, s, hs, fun v h ↦ hsupp v ?_⟩
  · calc ‖y‖⁻¹ * y v ≤ ‖y‖⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left (hle v) hinv.le
      _ = 1 := inv_mul_cancel₀ hn.ne'
  · calc ‖y‖⁻¹ * y v₀ = ‖y‖⁻¹ * ‖y‖ := by rw [hv]
      _ = 1 := inv_mul_cancel₀ hn.ne'
  · exact (mul_pos_iff_of_pos_left hinv).mp h

end Space

end

end BorsukMutualDomination.Construction
