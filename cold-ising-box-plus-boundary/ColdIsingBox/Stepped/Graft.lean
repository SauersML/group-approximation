/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Slab

/-!
# A stepped interface as a flat interface grafted onto its special group

Let `c` be the columns of the interface made by the base and the walls of the special group, and `a`
the columns of the flat interface made by the standard groups.  At each cell one of them is flat.
`graft c a` shifts the other one by the height of the flat one.

* `graft_compose`: the stepped interface is `graft c a`.
* `graft_injective`: `a` can be read from `graft c a`.
* `graft_change`: changing `a` in one column, where `c` is flat, changes `graft c a` in the same
  column, shifted by the height of `c`.

So a path of single changes of flat interfaces which changes only cells where `c` is flat becomes a
path of single changes of stepped interfaces, and the steps can be undone.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose

variable {k : ℕ} {g : Cell k → ℤ} {b₀ : Cell k → Col} {F T : Finset (Cell k → Col)}
  {c a a' : Cell k → Col}

/-- The flat configuration `a` grafted onto `c`. -/
noncomputable def graft (c a : Cell k → Col) : Cell k → Col := fun x ↦
  if Regular (c x) then shift (height (c x)) (a x) else shift (height (a x)) (c x)

/-- At each cell one of the two configurations is flat. -/
def Compatible (c a : Cell k → Col) : Prop := ∀ x, Regular (c x) ∨ Regular (a x)

/-- **The interface with the walls in `T` added is the graft of their flat interface.** -/
theorem graft_compose (P : Facts k) (hF : IsFamily g b₀ F) (hT : T ⊆ F)
    (hsep : Groups.Separate T) :
    Compatible (compose b₀ (F \ T)) (Groups.conf T) ∧
      compose b₀ F = graft (compose b₀ (F \ T)) (Groups.conf T) := by
  have key : ∀ x, (Regular (compose b₀ (F \ T) x) ∨ Regular (Groups.conf T x)) ∧
      compose b₀ F x = graft (compose b₀ (F \ T)) (Groups.conf T) x := by
    intro x
    unfold graft
    by_cases hreg : ∀ b ∈ T, Regular (b x)
    · have h₁ := compose_of_regular_part P hF hT hreg
      have h₂ := Groups.conf_of_regular P hsep hreg
      obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ∑ b ∈ T, height (b x) := ⟨_, rfl⟩
      rw [← ht] at h₁ h₂
      refine ⟨Or.inr ⟨t, h₂⟩, ?_⟩
      split_ifs with hc
      · obtain ⟨s, hs⟩ := hc
        rw [h₁, h₂, hs, height_flat, P.shift_flat, P.shift_flat, add_comm]
      · rw [h₁, h₂, height_flat]
    · obtain ⟨b, hbT, hirr⟩ : ∃ b ∈ T, ¬ Regular (b x) := by
        by_contra h
        exact hreg fun b hb ↦ by
          by_contra hb'
          exact h ⟨b, hb, hb'⟩
      have hnear := near_of_irregular P hirr
      have hbF : b ∈ insert b₀ F := Finset.mem_insert_of_mem (hT hbT)
      have h₀ : b₀ ∉ F := notMem_base P hF
      have hsub : insert b₀ (F \ T) ⊆ insert b₀ F :=
        Finset.insert_subset_insert b₀ Finset.sdiff_subset
      have hne : ∀ d ∈ insert b₀ (F \ T), d ≠ b := by
        intro d hd e
        rcases Finset.mem_insert.1 hd with h | h
        · exact h₀ (by rw [← h, e]; exact hT hbT)
        · exact (Finset.mem_sdiff.1 h).2 (by rw [e]; exact hbT)
      have hr : ∀ d ∈ insert b₀ (F \ T), Regular (d x) := fun d hd ↦
        regular_other hF hbF (hsub hd) (hne d hd) hnear
      obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ∑ d ∈ insert b₀ (F \ T), height (d x) := ⟨_, rfl⟩
      have hcore : compose b₀ (F \ T) x = flat s := by
        rw [hs]
        exact compose_of_regular hr
      have h₀' : (fun _ : Cell k ↦ flat 0) ∉ T := notMem_base P hsep.isFamily
      obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ∑ d ∈ T.erase b, height (d x) := ⟨_, rfl⟩
      have h₁ : compose b₀ F x = shift (s + t) (b x) := by
        rw [compose_near_bad P hF hbF hnear]
        have hsplit : (insert b₀ F).erase b = insert b₀ (F \ T) ∪ T.erase b := by
          ext d
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hdb, h | h⟩
            · exact Or.inl (Or.inl h)
            · by_cases hdT : d ∈ T
              · exact Or.inr ⟨hdb, hdT⟩
              · exact Or.inl (Or.inr ⟨h, hdT⟩)
          · rintro (h | ⟨hdb, hdT⟩)
            · refine ⟨hne d (Finset.mem_insert.2 (h.imp_right Finset.mem_sdiff.2)), ?_⟩
              exact h.imp_right And.left
            · exact ⟨hdb, Or.inr (hT hdT)⟩
        have hdis : Disjoint (insert b₀ (F \ T)) (T.erase b) := by
          rw [Finset.disjoint_left]
          intro d hd hdT
          have hdT' := (Finset.mem_erase.1 hdT).2
          rcases Finset.mem_insert.1 hd with h | h
          · exact h₀ (by rw [← h]; exact hT hdT')
          · exact (Finset.mem_sdiff.1 h).2 hdT'
        rw [hsplit, Finset.sum_union hdis, ← hs, ← ht]
      have h₂ : Groups.conf T x = shift t (b x) := by
        change compose (fun _ ↦ flat 0) T x = _
        rw [compose_near_bad P hsep.isFamily (Finset.mem_insert_of_mem hbT) hnear,
          Finset.erase_insert_of_ne (fun e ↦ h₀' (by rw [e]; exact hbT)),
          Finset.sum_insert (fun h ↦ h₀' (Finset.mem_erase.1 h).2), height_flat, zero_add, ← ht]
      refine ⟨Or.inl ⟨s, hcore⟩, ?_⟩
      rw [if_pos (⟨s, hcore⟩ : Regular (compose b₀ (F \ T) x)), hcore, height_flat, h₁, h₂,
        shift_shift, add_comm s t]
  exact ⟨fun x ↦ (key x).1, funext fun x ↦ (key x).2⟩

/-- **The flat configuration can be read from the graft.** -/
theorem graft_injective (hc : ∀ x, IsColumn (c x)) (h : Compatible c a) (h' : Compatible c a')
    (e : graft c a = graft c a') : a = a' := by
  funext x
  have ex := congrFun e x
  unfold graft at ex
  by_cases hr : Regular (c x)
  · rw [if_pos hr, if_pos hr] at ex
    funext z
    have h₁ := congrFun ex (z + height (c x))
    change a x (z + height (c x) - height (c x)) = a' x (z + height (c x) - height (c x)) at h₁
    rwa [add_sub_cancel_right] at h₁
  · rw [if_neg hr, if_neg hr] at ex
    obtain ⟨t, ht⟩ := (h x).resolve_left hr
    obtain ⟨t', ht'⟩ := (h' x).resolve_left hr
    have h₁ := congrArg height ex
    rw [height_shift (hc x), height_shift (hc x), ht, ht', height_flat, height_flat] at h₁
    rw [ht, ht', add_left_cancel h₁]

/-- **A change where `c` is flat** moves up by the height of `c`. -/
theorem graft_change {x₀ : Cell k} {z₀ : ℤ} (hr : Regular (c x₀))
    (h : ∀ x z, (x, z) ≠ (x₀, z₀) → a' x z = a x z) (x : Cell k) (z : ℤ)
    (hxz : (x, z) ≠ (x₀, z₀ + height (c x₀))) (hc : Compatible c a) (hc' : Compatible c a') :
    graft c a' x z = graft c a x z := by
  unfold graft
  by_cases hx : Regular (c x)
  · rw [if_pos hx, if_pos hx]
    refine h x (z - height (c x)) fun e ↦ hxz ?_
    obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ e
    rw [Prod.mk.injEq]
    refine ⟨e₁, ?_⟩
    rw [← e₁]
    omega
  · rw [if_neg hx, if_neg hx]
    have e : a' x = a x := funext fun w ↦ h x w fun e ↦ hx (by
      obtain ⟨e₁, -⟩ := Prod.mk.injEq .. ▸ e
      rw [e₁]
      exact hr)
    rw [e]

end ColdIsing.Stepped
