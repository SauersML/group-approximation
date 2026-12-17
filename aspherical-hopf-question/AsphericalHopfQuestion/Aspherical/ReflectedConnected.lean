/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ReflectionManifold

/-!
# A reflected space is path connected

`Reflected.pathConnectedSpace`: a reflected space is path connected if the space is, there are finitely
many mirrors, and no mirror is empty.  Two points over the same point `x` are joined if they differ only
at mirrors through `x`; so a path can change the sign that belongs to a mirror at a point of this mirror.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

variable {W J : Type*} [TopologicalSpace W] {F : J → Set W}

/-- Two points over the same point `x` of `W` are joined if they differ only at mirrors that contain `x`. -/
theorem Reflected.joined_over {x : W} {a b : J → ℝ} (ha : (x, a) ∈ Reflected F) (hb : (x, b) ∈ Reflected F)
    (h : ∀ j, x ∈ F j ∨ a j = b j) :
    Joined (⟨(x, a), ha⟩ : Reflected F) (⟨(x, b), hb⟩ : Reflected F) := by
  have hm : ∀ t : unitInterval, (x, fun j ↦ (1 - (t : ℝ)) * a j + (t : ℝ) * b j) ∈ Reflected F := by
    intro t j
    show (x ∈ F j ∧ abs ((1 - (t : ℝ)) * a j + (t : ℝ) * b j) ≤ 1) ∨
      abs ((1 - (t : ℝ)) * a j + (t : ℝ) * b j) = 1
    rcases h j with h | h
    · have h1 : -1 ≤ a j ∧ a j ≤ 1 := abs_le.1 (Reflected.abs_le_one (⟨(x, a), ha⟩ : Reflected F) j)
      have h2 : -1 ≤ b j ∧ b j ≤ 1 := abs_le.1 (Reflected.abs_le_one (⟨(x, b), hb⟩ : Reflected F) j)
      have h3 : 0 ≤ (t : ℝ) := t.2.1
      have h4 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      have h5 := mul_nonneg h4 (neg_le_iff_add_nonneg.1 h1.1)
      have h6 := mul_nonneg h3 (neg_le_iff_add_nonneg.1 h2.1)
      have h7 := mul_nonneg h4 (sub_nonneg.2 h1.2)
      have h8 := mul_nonneg h3 (sub_nonneg.2 h2.2)
      exact Or.inl ⟨h, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
    · have e : (1 - (t : ℝ)) * a j + (t : ℝ) * b j = a j := by
        rw [← h]
        ring
      rw [e]
      exact ha j
  refine ⟨⟨⟨fun t ↦ ⟨_, hm t⟩, ?_⟩, ?_, ?_⟩⟩
  · exact Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun j ↦
      ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const))) _
  · refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    show (1 - (0 : ℝ)) * a j + (0 : ℝ) * b j = a j
    ring
  · refine Subtype.ext (Prod.ext rfl (funext fun j ↦ ?_))
    show (1 - (1 : ℝ)) * a j + (1 : ℝ) * b j = b j
    ring

/-- In one of the copies of `W` all points are joined, if `W` is path connected. -/
theorem Reflected.joined_along [PathConnectedSpace W] {a : J → ℝ} (ha : ∀ j, abs (a j) = 1) (x y : W) :
    Joined (⟨(x, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F)
      (⟨(y, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F) := by
  have h : Continuous fun z : W ↦ (⟨(z, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F) :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact ⟨(PathConnectedSpace.somePath x y).map h⟩

/-- **The reflected space is path connected** if the space is, there are finitely many mirrors, and no
mirror is empty. -/
theorem Reflected.pathConnectedSpace [PathConnectedSpace W] [Finite J] (hF : ∀ j, (F j).Nonempty) :
    PathConnectedSpace (Reflected F) := by
  classical
  cases nonempty_fintype J
  obtain ⟨x₁⟩ : Nonempty W := PathConnectedSpace.nonempty
  have h1 : ∀ j : J, abs ((1 : J → ℝ) j) = 1 := fun _ ↦ abs_one
  have key : ∀ (s : Finset J) (x : W) (a : J → ℝ) (ha : ∀ j, abs (a j) = 1), (∀ j, j ∉ s → a j = 1) →
      Joined (⟨(x, a), fun j ↦ Or.inr (ha j)⟩ : Reflected F)
        (⟨(x₁, 1), fun j ↦ Or.inr (h1 j)⟩ : Reflected F) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x a ha h
      obtain rfl : a = 1 := funext fun j ↦ h j (Finset.notMem_empty j)
      exact Reflected.joined_along ha x x₁
    | insert i s _ ih =>
      intro x a ha h
      obtain ⟨y, hy⟩ := hF i
      have hb : ∀ j, abs (Function.update a i 1 j) = 1 := by
        intro j
        by_cases e : j = i
        · rw [e, Function.update_self]
          exact abs_one
        · rw [Function.update_of_ne e]
          exact ha j
      refine ((Reflected.joined_along ha x y).trans (Reflected.joined_over _ (fun j ↦ Or.inr (hb j))
        fun j ↦ ?_)).trans (ih y _ hb fun j hj ↦ ?_)
      · by_cases e : j = i
        · refine Or.inl ?_
          rw [e]
          exact hy
        · exact Or.inr (Function.update_of_ne e _ _).symm
      · by_cases e : j = i
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h j fun h' ↦ (Finset.mem_insert.1 h').elim e hj
  have all : ∀ m : Reflected F, Joined m (⟨(x₁, 1), fun j ↦ Or.inr (h1 j)⟩ : Reflected F) := by
    rintro ⟨⟨x, a⟩, hm⟩
    obtain ⟨b, hb, hab⟩ : ∃ b : J → ℝ, (∀ j, abs (b j) = 1) ∧ ∀ j, abs (a j) = 1 → a j = b j := by
      refine ⟨fun j ↦ if abs (a j) = 1 then a j else 1, fun j ↦ ?_, fun j h ↦ (if_pos h).symm⟩
      show abs (if abs (a j) = 1 then a j else 1) = 1
      split_ifs with h
      · exact h
      · exact abs_one
    refine (Reflected.joined_over hm (fun j ↦ Or.inr (hb j)) fun j ↦ ?_).trans
      (key Finset.univ x b hb fun j hj ↦ absurd (Finset.mem_univ j) hj)
    exact (hm j).imp (fun h ↦ h.1) (hab j)
  exact ⟨⟨⟨(x₁, 1), fun j ↦ Or.inr (h1 j)⟩⟩, fun m m' ↦ (all m).trans (all m').symm⟩

end AsphericalHopfQuestion.Aspherical
