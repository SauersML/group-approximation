/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Reflection

/-!
# The part of a reflected space over a piece of the space

Let `w : X → W` be an embedding into a space with mirrors `F j`.

* `Reflected.over`: the part of `Reflected F` over the range of `w` is `X` reflected in its own mirrors.
* `Reflected.overFree`: if the range of `w` meets no mirror, then this part is `X × (J → Bool)`, that is
  one copy of `X` for each choice of signs.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

variable {X W J : Type*} [TopologicalSpace X] [TopologicalSpace W] {F : J → Set W} {w : X → W}

/-- The point of `X` under a point of the reflected space. -/
def Reflected.back (hw : IsEmbedding w) (z : {z : Reflected F | z.1.1 ∈ range w}) : X :=
  hw.toHomeomorph.symm ⟨z.1.1.1, z.2⟩

theorem Reflected.back_spec (hw : IsEmbedding w) (z : {z : Reflected F | z.1.1 ∈ range w}) :
    w (Reflected.back hw z) = z.1.1.1 :=
  congrArg Subtype.val (hw.toHomeomorph.apply_symm_apply ⟨z.1.1.1, z.2⟩)

theorem Reflected.continuous_back (hw : IsEmbedding w) : Continuous (Reflected.back (F := F) hw) :=
  hw.toHomeomorph.symm.continuous.comp
    ((continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)

/-- **The part over a piece is the piece reflected.** -/
def Reflected.over (hw : IsEmbedding w) {F₀ : J → Set X} (h : ∀ x j, x ∈ F₀ j ↔ w x ∈ F j) :
    Reflected F₀ ≃ₜ {z : Reflected F | z.1.1 ∈ range w} where
  toFun a := ⟨⟨(w a.1.1, a.1.2), fun j ↦ (a.2 j).imp (fun e ↦ ⟨(h _ j).1 e.1, e.2⟩) id⟩,
    mem_range_self _⟩
  invFun z := ⟨(Reflected.back hw z, z.1.1.2), fun j ↦ (z.1.2 j).imp
    (fun e ↦ ⟨(h (Reflected.back hw z) j).2 (by rw [Reflected.back_spec hw z]; exact e.1), e.2⟩) id⟩
  left_inv _ := Subtype.ext (Prod.ext (hw.injective (Reflected.back_spec hw _)) rfl)
  right_inv z := Subtype.ext (Subtype.ext (Prod.ext (Reflected.back_spec hw z) rfl))
  continuous_toFun := (Continuous.subtype_mk ((hw.continuous.comp (continuous_fst.comp
    continuous_subtypeVal)).prodMk (continuous_snd.comp continuous_subtypeVal)) _).subtype_mk _
  continuous_invFun := ((Reflected.continuous_back hw).prodMk
    (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))).subtype_mk _

/-! ## A piece without mirrors -/

/-- `1` for `true` and `-1` for `false`. -/
def signOf (b : Bool) : ℝ := bif b then 1 else -1

theorem abs_signOf (b : Bool) : abs (signOf b) = 1 := by
  cases b
  · show abs (-1 : ℝ) = 1
    rw [abs_neg, abs_one]
  · exact abs_one

theorem decide_signOf (b : Bool) : decide (0 < signOf b) = b := by
  cases b
  · refine decide_eq_false ?_
    show ¬ (0 : ℝ) < -1
    norm_num
  · exact decide_eq_true (show (0 : ℝ) < 1 from one_pos)

theorem signOf_decide {y : ℝ} (h : abs y = 1) : signOf (decide (0 < y)) = y := by
  rcases (abs_eq zero_le_one).1 h with rfl | rfl
  · rw [decide_eq_true (one_pos : (0 : ℝ) < 1)]
    rfl
  · rw [decide_eq_false (by norm_num : ¬ (0 : ℝ) < -1)]
    rfl

/-- Over a piece without mirrors all numbers are signs. -/
theorem Reflected.abs_eq_one (hw : IsEmbedding w) (h : ∀ x j, w x ∉ F j)
    (z : {z : Reflected F | z.1.1 ∈ range w}) (j : J) : abs (z.1.1.2 j) = 1 :=
  (z.1.2 j).resolve_left fun e ↦ h (Reflected.back hw z) j (by rw [Reflected.back_spec hw z]; exact e.1)

theorem Reflected.continuous_signs (hw : IsEmbedding w) (h : ∀ x j, w x ∉ F j) (j : J) :
    Continuous fun z : {z : Reflected F | z.1.1 ∈ range w} ↦ decide (0 < z.1.1.2 j) := by
  have c : Continuous fun z : {z : Reflected F | z.1.1 ∈ range w} ↦ z.1.1.2 j :=
    (continuous_apply j).comp (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have e1 : (fun z : {z : Reflected F | z.1.1 ∈ range w} ↦ decide (0 < z.1.1.2 j)) ⁻¹' {true} =
      {z | 0 < z.1.1.2 j} := ext fun _ ↦ decide_eq_true_iff
  have e2 : {z : {z : Reflected F | z.1.1 ∈ range w} | 0 < z.1.1.2 j} = {z | 0 ≤ z.1.1.2 j} := by
    ext z
    constructor
    · intro h1
      have h3 : (0 : ℝ) < z.1.1.2 j := h1
      exact h3.le
    · intro h1
      have h3 : (0 : ℝ) ≤ z.1.1.2 j := h1
      have h4 : (0 : ℝ) < z.1.1.2 j := lt_of_le_of_ne h3 fun e ↦ by
        have h2 := Reflected.abs_eq_one hw h z j
        rw [← e, abs_zero] at h2
        exact zero_ne_one h2
      exact h4
  refine (continuous_bool_rng true).2 ?_
  rw [e1]
  refine ⟨?_, isOpen_lt continuous_const c⟩
  rw [e2]
  exact isClosed_le continuous_const c

/-- **The part over a piece without mirrors** consists of copies of the piece, one for each choice of
signs. -/
def Reflected.overFree (hw : IsEmbedding w) (h : ∀ x j, w x ∉ F j) :
    X × (J → Bool) ≃ₜ {z : Reflected F | z.1.1 ∈ range w} where
  toFun a := ⟨⟨(w a.1, fun j ↦ signOf (a.2 j)), fun _ ↦ Or.inr (abs_signOf _)⟩, mem_range_self _⟩
  invFun z := (Reflected.back hw z, fun j ↦ decide (0 < z.1.1.2 j))
  left_inv a := Prod.ext (hw.injective (Reflected.back_spec hw _)) (funext fun j ↦ decide_signOf (a.2 j))
  right_inv z := Subtype.ext (Subtype.ext (Prod.ext (Reflected.back_spec hw z)
    (funext fun j ↦ signOf_decide (Reflected.abs_eq_one hw h z j))))
  continuous_toFun := (Continuous.subtype_mk ((hw.continuous.comp continuous_fst).prodMk
    (continuous_pi fun j ↦ (continuous_of_discreteTopology (f := signOf)).comp
      ((continuous_apply j).comp continuous_snd))) _).subtype_mk _
  continuous_invFun := (Reflected.continuous_back hw).prodMk
    (continuous_pi fun j ↦ Reflected.continuous_signs hw h j)

end

end AsphericalHopfQuestion.Aspherical
