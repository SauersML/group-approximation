/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Translate

/-!
# Chains of blocks

A *block* is a field which is straight outside the times `[0, n)` and clear at the times `0` and
`n`.  A *front* is a field with a clear time at which further blocks can be attached.  Attaching a
block glues it, translated, to the front.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s : ℤ} {r N₀ : ℕ}

/-- A field with straight tails, one group, which is an interface. -/
structure Good (s : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col) : Prop where
  near : NearPath s σ a
  tail : Tail s a
  interface : IsInterface a
  group : OneGroup a
  even : ∀ t : ℤ, (σ t + t + s) % 2 = 0

theorem Good.few {σ : ℤ → ℤ} {a : Cell 2 → Col} (h : Good s σ a) : FewWalls a :=
  few_of_tail h.near h.tail

theorem Good.tr {σ : ℤ → ℤ} {a : Cell 2 → Col} (h : Good s σ a) (w : Cell 2) :
    Good s (fun t ↦ σ (t - (w 0 - w 1)) + (w 0 + w 1)) ((tr w).map a) :=
  ⟨nearPath_tr h.near, tail_tr h.tail, (Stepped.tr w).isInterface_map h.interface,
    oneGroup_tr h.near h.few h.group, fun t ↦ by
      have := h.even (t - (w 0 - w 1))
      omega⟩

/-- A field with a clear time `T` at which its position is `Y`. -/
structure Front (r N₀ : ℕ) (s T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col) : Prop
    extends Good s σ a where
  clear : Clear r N₀ s a ∅ T
  at_time : AtTime s a T Y

/-- A field with a clear time at the start and one at the end, `n` later. -/
structure Block (r N₀ : ℕ) (s : ℤ) where
  n : ℕ
  u : ℤ
  v : ℤ
  σ : ℤ → ℤ
  b : Cell 2 → Col
  good : Good s σ b
  straight : ∀ t : ℤ, t < 0 ∨ (n : ℤ) ≤ t → texc s b t = 0
  clear_start : Clear r N₀ s b ∅ 0
  clear_end : Clear r N₀ s b ∅ n
  at_start : AtTime s b 0 u
  at_end : AtTime s b n v

/-- The translation which moves the start of a block to the time `T` and the position `Y`. -/
def place (T Y u : ℤ) : Cell 2 := ![(Y - u + T) / 2, (Y - u - T) / 2]

theorem place_spec {s T Y u : ℤ} (hY : (Y + T + s) % 2 = 0) (hu : (u + 0 + s) % 2 = 0) :
    place T Y u 0 - place T Y u 1 = T ∧ place T Y u 0 + place T Y u 1 = Y - u := by
  simp only [place, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

variable {T Y : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col}

/-- The field of the front `a` with the block `B` attached at `T`. -/
noncomputable def attach (T Y : ℤ) (a : Cell 2 → Col) (B : Block r N₀ s) : Cell 2 → Col :=
  glue s T a ((tr (place T Y B.u)).map B.b)

theorem junction_attach (room : 7 ≤ r) (load : 27 ≤ N₀) (h : Front r N₀ s T Y σ a)
    (B : Block r N₀ s) :
    Junction r N₀ s T σ (fun t ↦ B.σ (t - T) + (Y - B.u)) a ((tr (place T Y B.u)).map B.b) := by
  obtain ⟨e1, e2⟩ := place_spec h.at_time.1 B.at_start.1
  have near := nearPath_tr (w := place T Y B.u) B.good.near
  rw [e1, e2] at near
  have at0 := atTime_tr (w := place T Y B.u) B.at_start
  rw [e1, e2, zero_add, add_sub_cancel] at at0
  have cl := clear_tr (w := place T Y B.u) B.clear_start
  rw [e1, zero_add] at cl
  exact ⟨room, load, h.near, near, fun x hx ↦
    (h.at_time.2 x hx).trans (at0.2 x hx).symm, h.clear, cl⟩

/-- **Attaching a block gives a front again.** -/
theorem front_attach (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
    (h : Front r N₀ s T Y σ a) (B : Block r N₀ s) :
    ∃ σ', Front r N₀ s (T + B.n) (Y - B.u + B.v) σ' (attach T Y a B) := by
  obtain ⟨e1, e2⟩ := place_spec h.at_time.1 B.at_start.1
  have J := junction_attach room load h B
  have Bg := B.good.tr (place T Y B.u)
  have K := J.joint h.tail Bg.tail
  have le : T ≤ T + B.n := by omega
  have cl := clear_tr (w := place T Y B.u) B.clear_end
  rw [e1, add_comm] at cl
  have atn := atTime_tr (w := place T Y B.u) B.at_end
  rw [e1, e2, add_comm, add_comm B.v] at atn
  refine ⟨_, ⟨J.near, J.tail h.tail Bg.tail, K.isInterface h.interface Bg.interface,
    K.oneGroup big h.group Bg.group, fun t ↦ by
      split_ifs
      exacts [h.even t, by
        have e := Bg.even t
        rwa [e1, e2] at e]⟩, (J.clear_iff_right le).2 cl, ?_⟩
  refine ⟨atn.1, fun x hx ↦ ?_⟩
  unfold attach
  rw [J.glue_right (by omega)]
  exact atn.2 x hx

/-- The excess of the field with the block attached. -/
theorem texc_attach (room : 7 ≤ r) (load : 27 ≤ N₀) (h : Front r N₀ s T Y σ a)
    (B : Block r N₀ s) (t : ℤ) :
    texc s (attach T Y a B) t = if t < T then texc s a t else texc s B.b (t - T) := by
  obtain ⟨e1, -⟩ := place_spec h.at_time.1 B.at_start.1
  have J := junction_attach room load h B
  unfold attach
  split_ifs with c
  · exact J.texc_lt c
  · rw [J.texc_ge (not_lt.1 c), texc_tr', e1]

end ColdIsing.Stepped
