/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Defs

/-!
# Calculating in a strict infinity-category

The composite as a relation, also in a product of two infinity-categories, and the arrows that are
built from given ones by composing. Nothing here is new; it is the notation in which Steiner's
theorem is proved in the files after this one.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u v

namespace InfCat

variable {X : Type u} (C : InfCat X)

/-- The composite as a relation: `z` is `x #_n y`. -/
def Is (n : ℕ) (x y z : X) : Prop := ∃ h, C.comp n x y h = z

/-- What is built from the arrows `g b` by composing. -/
inductive Gen {B : Type v} (g : B → X) : X → Prop
  | gen (b : B) : Gen g (g b)
  | comp {n : ℕ} {x y z : X} (h : C.Is n x y z) (hx : Gen g x) (hy : Gen g y) : Gen g z

variable {C}

theorem Is.unique {n : ℕ} {x y z z' : X} (h : C.Is n x y z) (h' : C.Is n x y z') : z = z' := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  rfl

theorem Is.glue {n : ℕ} {x y z : X} (h : C.Is n x y z) : C.tgt n x = C.src n y := by
  obtain ⟨a, -⟩ := h
  exact a

theorem exists_is {n : ℕ} {x y : X} (h : C.tgt n x = C.src n y) : ∃ z, C.Is n x y z :=
  ⟨_, h, rfl⟩

/-- Composing with an end changes nothing. -/
theorem is_left {n : ℕ} {s x : X} (h : C.src n x = s) : C.Is n s x x := by
  subst h
  exact ⟨C.tgt_src_ge x le_rfl, C.src_comp_self ..⟩

theorem is_right {n : ℕ} {t x : X} (h : C.tgt n x = t) : C.Is n x t x := by
  subst h
  exact ⟨(C.src_tgt_ge x le_rfl).symm, C.comp_tgt_self ..⟩

/-- `x (y z) = (x y) z`, with the brackets moved to the left. -/
theorem Is.assoc_left {n : ℕ} {x y z yz t : X} (h : C.Is n x yz t) (h' : C.Is n y z yz) :
    ∃ xy, C.Is n x y xy ∧ C.Is n xy z t := by
  obtain ⟨b, rfl⟩ := h'
  obtain ⟨a, rfl⟩ := h
  obtain ⟨c, d, e⟩ := C.assoc n x y z b a
  exact ⟨_, ⟨c, rfl⟩, ⟨d, e.symm⟩⟩

/-- `(x y) z = x (y z)`, with the brackets moved to the right. -/
theorem Is.assoc_right {n : ℕ} {x y z xy t : X} (h : C.Is n xy z t) (h' : C.Is n x y xy) :
    ∃ yz, C.Is n y z yz ∧ C.Is n x yz t := by
  obtain ⟨b, rfl⟩ := h'
  obtain ⟨a, rfl⟩ := h
  obtain ⟨c, d, e⟩ := C.assoc' n x y z b a
  exact ⟨_, ⟨c, rfl⟩, ⟨d, e.symm⟩⟩

/-- Interchange: rows `x y`, `z w` in direction `n`, columns in direction `k < n`. -/
theorem Is.inter {k n : ℕ} {x y z w xy zw t : X} (hk : k < n) (h₁ : C.Is n x y xy)
    (h₂ : C.Is n z w zw) (h₃ : C.Is k xy zw t) :
    ∃ xz yw, C.Is k x z xz ∧ C.Is k y w yw ∧ C.Is n xz yw t := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  obtain ⟨c, rfl⟩ := h₃
  obtain ⟨d, e, f, h⟩ := C.interchange x y z w a b c hk
  exact ⟨_, _, ⟨d, rfl⟩, ⟨e, rfl⟩, ⟨f, h.symm⟩⟩

/-- A composite in a low direction is one in a high direction: first `u`, then `v`. -/
theorem Is.first_left {k n : ℕ} {u v t : X} (hk : k < n) (h : C.Is k u v t) :
    ∃ p q, C.Is k u (C.src n v) p ∧ C.Is k (C.tgt n u) v q ∧ C.Is n p q t :=
  Is.inter hk (is_right rfl) (is_left rfl) h

/-- A composite in a low direction is one in a high direction: first `v`, then `u`. -/
theorem Is.first_right {k n : ℕ} {u v t : X} (hk : k < n) (h : C.Is k u v t) :
    ∃ p q, C.Is k (C.src n u) v p ∧ C.Is k u (C.tgt n v) q ∧ C.Is n p q t :=
  Is.inter hk (is_left rfl) (is_right rfl) h

/-! ### Dimension -/

theorem HasDim.le_of_src_eq {n m : ℕ} {x : X} (h : C.HasDim n x) (hm : C.src m x = x) : n ≤ m := by
  by_contra hlt
  exact h.2 m (not_le.1 hlt) hm

/-! ### The product -/

theorem prod_is_iff {Y : Type v} {D : InfCat Y} {n : ℕ} {p q r : X × Y} :
    (C.prod D).Is n p q r ↔ C.Is n p.1 q.1 r.1 ∧ D.Is n p.2 q.2 r.2 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨congrArg Prod.fst h, rfl⟩, ⟨congrArg Prod.snd h, rfl⟩⟩
  · rintro ⟨⟨h, e⟩, ⟨h', e'⟩⟩
    exact ⟨Prod.ext h h', Prod.ext e e'⟩

end InfCat

end HenryConjecture641.Lib
