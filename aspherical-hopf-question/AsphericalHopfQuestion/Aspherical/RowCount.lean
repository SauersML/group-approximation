/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.RowIso

/-!
# The number of vertices of the graph of the row

`exists_rowGraph_isRow` gives a finite graph whose groups form a row.  Here its vertices are counted.  One
step of the tower, for laps of lengths `m` and `m'`, adds `10 (m + m' + 1)` vertices (`card_grown`).  The
tower starts with a circle of `4` vertices, and its steps use laps of lengths `8, 4`, then `4, 4`, then
`4, 4`.  So the graph has `4 + 130 + 90 + 90 = 314` vertices (`exists_rowGraph_card`).

Nothing says that this number is the smallest one.

The group of the subcomplex is Baumslag's one-relator group, see `RowGroup.lean`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-- One step of the tower adds `10 (m + m' + 1)` vertices, if the laps have lengths `m` and `m'`. -/
theorem card_grown {V : Type} [Fintype V] {G : SimpleGraph V} {Γ : Type} [Group Γ] {γ : Voltage G Γ}
    {v₀ : V} {a b : Γ} (l : Lap γ v₀ a) (l' : Lap γ v₀ b) :
    Fintype.card (Grown l l') = Fintype.card V + 10 * (l.len + l'.len + 1) := by
  have h : size l l' = l.len + l'.len + 1 := rfl
  simp only [Fintype.card_sum, ZMod.card]
  omega

/-- The group `Γ` is realized by a finite aspherical graph with `c` vertices, in which `a` and `b` have
laps of lengths `m` and `m'` at one vertex. -/
def IsCounted (Γ : Type) [Group Γ] (c : ℕ) (a b : Γ) (m m' : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (γ : Voltage G Γ) (v₀ : V),
    γ.IsUniversal ∧ Fintype.card V = c ∧ (∃ l : Lap γ v₀ a, l.len = m) ∧ ∃ l : Lap γ v₀ b, l.len = m'

section Step

variable {Γ : Type} [Group Γ] {c m m' : ℕ} {a b : Γ}

theorem IsCounted.swap (h : IsCounted Γ c a b m m') : IsCounted Γ c b a m' m := by
  obtain ⟨V, i₁, i₂, G, γ, v₀, hu, hc, hl, hl'⟩ := h
  exact ⟨V, i₁, i₂, G, γ, v₀, hu, hc, hl', hl⟩

/-- One step of the tower.  The new letter has a lap of length `4`. -/
theorem IsCounted.step (h : IsCounted Γ c a b m m') (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) :
    IsCounted (Letter hb ha) (c + 10 * (m + m' + 1)) HNNExtension.t (HNNExtension.of b) 4 m' := by
  obtain ⟨V, _, _, G, γ, v₀, hu, rfl, ⟨l, rfl⟩, ⟨l', rfl⟩⟩ := h
  exact ⟨Grown l l', inferInstance, Classical.decEq _, grow l l', growVoltage l l' hb ha,
    growOld l l' v₀, grow_isUniversal l l' hb ha hu, card_grown l l', ⟨letterLap l l' hb ha, rfl⟩,
    ⟨oldLap l l' hb ha l', rfl⟩⟩

/-- The last step, together with the subcomplex of the old group. -/
theorem IsCounted.exists_sub (h : IsCounted Γ c a b m m') (hb : Function.Injective (zpowersHom Γ b))
    (ha : Function.Injective (zpowersHom Γ a)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V) (G : SimpleGraph V)
      (γ : Voltage G (Letter hb ha)) (V₁ : Set V), Fintype.card V = c + 10 * (m + m' + 1) ∧
      γ.IsUniversal ∧ γ.IsSub (HNNExtension.of : Γ →* Letter hb ha).range V₁ := by
  obtain ⟨V, _, _, G, γ, v₀, hu, rfl, ⟨l, rfl⟩, ⟨l', rfl⟩⟩ := h
  exact ⟨Grown l l', inferInstance, Classical.decEq _, ⟨growOld l l' v₀⟩, grow l l',
    growVoltage l l' hb ha, Set.range (growOld l l'), card_grown l l',
    grow_isUniversal l l' hb ha hu, grow_isSub l l' hb ha hu⟩

end Step

/-- The circle with four vertices.  The generator has a lap of length `4`, and its square has one of length
`8`. -/
theorem isCounted_int :
    IsCounted (Multiplicative ℤ) 4 (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1) 8 4 := by
  obtain ⟨h₁, h₂, h₃⟩ := necklace_spec (le_refl 4)
  exact ⟨Fin 4, inferInstance, inferInstance, necklace 4, necklaceVoltage (le_refl 4), 0, ⟨h₁, h₂, h₃⟩,
    Fintype.card_fin 4, ⟨(circleLap.mul circleLap).cast rfl, rfl⟩, ⟨circleLap, rfl⟩⟩

/-- **The graph of the row has `314` vertices.** -/
theorem exists_rowGraph_card : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (G : SimpleGraph V) (γ : Voltage G RowG) (V₁ : Set V), Fintype.card V = 314 ∧
    γ.IsUniversal ∧ γ.IsSub (HNNExtension.of : RowA →* RowG).range V₁ := by
  have h₁ : IsCounted RowB 134 HNNExtension.t rowY 4 4 := isCounted_int.step _ _
  have h₂ : IsCounted RowA 224 HNNExtension.t (HNNExtension.of rowY) 4 4 := h₁.step _ _
  exact h₂.swap.exists_sub _ _

/-- **A finite aspherical complex with `314` vertices and a full aspherical subcomplex whose groups form a
row.** -/
theorem exists_rowGraph_isRow_card : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (G : SimpleGraph V) (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (γ : Voltage G Γ)
    (l : Γ →* Multiplicative ℤ) (A : Subgroup Γ) (V₁ : Set V),
    Fintype.card V = 314 ∧ γ.IsUniversal ∧ γ.IsSub A V₁ ∧ IsRow l A := by
  obtain ⟨V, i₁, i₂, i₃, G, γ, V₁, hc, hu, hs⟩ := exists_rowGraph_card
  obtain ⟨E, e, h⟩ := exists_rowG
  haveI : Countable RowGroup.Gam := RowGroup.countable_hnn _ _
  exact ⟨V, i₁, i₂, i₃, G, RowG, inferInstance, Countable.of_equiv _ E.symm.toEquiv, γ,
    RowGroup.l.comp E.toMonoidHom, _, V₁, hc, hu, hs, isRow_of_equiv E e h RowGroup.isRow⟩

end

end AsphericalHopfQuestion.Aspherical
