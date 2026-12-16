/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Orders.Tower
public import LocallyIndicableNonsofic.Orders.TreeHNN

/-!
# Left-orderable and locally indicable at once

`Tame L`: the group `L` is left-orderable and locally indicable.  `RelTame K`: the subgroup `K` is relatively convex and relatively
indicable.  All constructions of `Cone.lean`, `HNN.lean` and `Tower.lean` keep both properties, and this file only puts the two
statements side by side.

(By a theorem of Burns and Hale each locally indicable group is left-orderable.  We do not use it.)
-/

@[expose] public section


namespace LocallyIndicableNonsofic.Orders

variable {L M : Type*} [Group L] [Group M]

/-- Left-orderable and locally indicable. -/
def Tame (L : Type*) [Group L] : Prop := LeftOrderable L ∧ LocallyIndicable L

/-- Relatively convex and relatively indicable. -/
def RelTame (K : Subgroup L) : Prop := RelConvex K ∧ RelIndicable K

theorem tame_iff : Tame L ↔ RelTame (⊥ : Subgroup L) := and_congr leftOrderable_iff locallyIndicable_iff

theorem RelTame.map {K : Subgroup M} (h : RelTame K) {f : M →* L} (hf : Function.Injective f) (hr : RelTame f.range) :
    RelTame (K.map f) := ⟨h.1.map hf hr.1, h.2.map hf hr.2⟩

theorem relTame_top : RelTame (⊤ : Subgroup L) := ⟨relConvex_top, relIndicable_top⟩

theorem relTame_ker (h : Tame L) (f : M →* L) : RelTame f.ker := ⟨relConvex_ker h.1 f, relIndicable_ker h.2 f⟩

theorem Tame.of_injective (h : Tame L) {f : M →* L} (hf : Function.Injective f) : Tame M :=
  ⟨h.1.of_injective hf, h.2.of_injective hf⟩

theorem Tame.of_range (h : Tame M) {f : M →* L} (hf : Function.Injective f) (hr : RelTame f.range) : Tame L :=
  ⟨h.1.of_range hf hr.1, h.2.of_range hf hr.2⟩

theorem Tame.pi {I : Type*} (h : Tame L) : Tame (I → L) := ⟨h.1.pi, h.2.pi⟩

theorem Tame.prod (h : Tame L) (k : Tame M) : Tame (L × M) := ⟨h.1.prod k.1, h.2.prod k.2⟩

theorem tame_of_subsingleton [Subsingleton L] : Tame L := ⟨leftOrderable_of_subsingleton, locallyIndicable_of_subsingleton⟩

section HNN

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

theorem relTame_range_of (hA : RelTame A) (hB : RelTame B) : RelTame (HNNExtension.of : G →* HNNExtension G A B φ).range :=
  ⟨relConvex_range_of hA.1 hB.1, relIndicable_range_of hA.2 hB.2⟩

theorem tame_hnn (hG : Tame G) (hA : RelTame A) (hB : RelTame B) : Tame (HNNExtension G A B φ) :=
  ⟨leftOrderable_hnn hG.1 hA.1 hB.1, locallyIndicable_hnn hG.2 hA.2 hB.2⟩

end HNN

theorem Tower.tame_tower {X Q : Type} [Group Q] {ρ : Q →* Equiv.Perm X} (h : Tame Q) : Tame (Tower ρ) := by
  obtain ⟨I, _, _, lab, h1, h2⟩ := Tower.exists_labels ρ
  exact ⟨h.1.of_labels lab h1 h2, h.2.of_labels lab h1 h2⟩

end LocallyIndicableNonsofic.Orders
