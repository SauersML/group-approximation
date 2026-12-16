/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Sofic/Mostly.lean` in the repository SauersML/group-approximation.
-/
module

public import KambitesQuestion54.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties that hold at most points of a finite set

`Mostly δ p` says that `p` fails at no more than `δ |Y|` points of the finite set `Y`. Such properties can be
combined, moved along permutations, and collected over a finite index set; the exceptional proportions add up.

The one fact with content is `exists_perm_mostly`: a map with an approximate right inverse agrees at most
points with a permutation.
-/

@[expose] public section

set_option autoImplicit false

namespace KambitesQuestion54

/-- `p` holds at all but at most `δ |Y|` points of `Y`. -/
def Mostly {Y : Type*} (δ : ℝ) (p : Y → Prop) : Prop :=
  ({y | ¬ p y}.ncard : ℝ) ≤ δ * Nat.card Y

namespace Mostly

section Finite

variable {Y : Type*} [Finite Y] {δ δ' : ℝ} {p q : Y → Prop}

theorem mono (h : Mostly δ p) (hpq : ∀ y, p y → q y) : Mostly δ q := by
  unfold Mostly at h ⊢
  refine le_trans (Nat.cast_le.mpr ?_) h
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro y hy hp
  exact hy (hpq y hp)

omit [Finite Y] in
theorem weaken (h : Mostly δ p) (hδ : δ ≤ δ') : Mostly δ' p := by
  unfold Mostly at h ⊢
  exact le_trans h (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))

omit [Finite Y] in
theorem of_forall (hδ : 0 ≤ δ) (h : ∀ y, p y) : Mostly δ p := by
  have hempty : {y | ¬ p y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy => hy (h y)
  unfold Mostly
  rw [hempty, Set.ncard_empty, Nat.cast_zero]
  exact mul_nonneg hδ (Nat.cast_nonneg _)

theorem and (hp : Mostly δ p) (hq : Mostly δ' q) : Mostly (δ + δ') fun y => p y ∧ q y := by
  have hsub : {y | ¬ (p y ∧ q y)} ⊆ {y | ¬ p y} ∪ {y | ¬ q y} := by
    intro y hy
    by_cases hpy : p y
    · exact Or.inr fun hqy => hy ⟨hpy, hqy⟩
    · exact Or.inl hpy
  have hcard : {y | ¬ (p y ∧ q y)}.ncard ≤ {y | ¬ p y}.ncard + {y | ¬ q y}.ncard :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hcast : ({y | ¬ (p y ∧ q y)}.ncard : ℝ) ≤ {y | ¬ p y}.ncard + {y | ¬ q y}.ncard := by
    exact_mod_cast hcard
  unfold Mostly at hp hq ⊢
  rw [add_mul]
  linarith

theorem comp_perm (h : Mostly δ p) (σ : Equiv.Perm Y) : Mostly δ fun y => p (σ y) := by
  unfold Mostly at h ⊢
  refine le_trans (Nat.cast_le.mpr ?_) h
  exact Set.ncard_le_ncard_of_injOn σ (fun _ hy => hy) σ.injective.injOn (Set.toFinite _)

theorem forall_finset {ι : Type*} (s : Finset ι) {r : ι → Y → Prop} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ s, Mostly δ (r i)) : Mostly (s.card * δ) fun y => ∀ i ∈ s, r i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_forall (mul_nonneg (Nat.cast_nonneg _) hδ) (by simp)
  | insert i s hi ih =>
      have hrest := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      have hboth := (h i (Finset.mem_insert_self i s)).and hrest
      have hsum : δ + s.card * δ ≤ ((insert i s).card : ℝ) * δ := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring)
      refine (hboth.weaken hsum).mono fun y hy j hj => ?_
      rcases Finset.mem_insert.mp hj with hji | hjs
      · rw [hji]
        exact hy.1
      · exact hy.2 j hjs

omit [Finite Y] in
theorem setOf_compl (p : Y → Prop) : ({y | p y} : Set Y)ᶜ = {y | ¬ p y} :=
  Set.ext fun _ => Iff.rfl

theorem ncard_add_ncard_not (p : Y → Prop) :
    ({y | p y}.ncard : ℝ) + {y | ¬ p y}.ncard = Nat.card Y := by
  have h := Set.ncard_add_ncard_compl ({y | p y} : Set Y) (Set.toFinite _) (Set.toFinite _)
  rw [setOf_compl] at h
  exact_mod_cast h

omit [Finite Y] in
theorem setOf_not_not (p : Y → Prop) : ({y | ¬ ¬ p y} : Set Y) = {y | p y} :=
  Set.ext fun _ => not_not

/-- A property that holds on a proportion of at least `1 - δ` holds mostly. -/
theorem of_le_proportion [Nonempty Y] (h : 1 - δ ≤ proportion {y | p y}) : Mostly δ p := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  unfold proportion at h
  rw [le_div_iff₀ hpos] at h
  have hsum := ncard_add_ncard_not p
  unfold Mostly
  linarith

/-- A property that holds on a proportion of at most `δ` fails mostly. -/
theorem not_of_proportion_le [Nonempty Y] (h : proportion {y | p y} ≤ δ) :
    Mostly δ fun y => ¬ p y := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  unfold proportion at h
  rw [div_le_iff₀ hpos] at h
  unfold Mostly
  rw [setOf_not_not]
  exact h

/-- The converse of `of_le_proportion`. -/
theorem le_proportion [Nonempty Y] (h : Mostly δ p) : 1 - δ ≤ proportion {y | p y} := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  unfold proportion
  rw [le_div_iff₀ hpos]
  have hsum := ncard_add_ncard_not p
  unfold Mostly at h
  linarith

/-- The converse of `not_of_proportion_le`. -/
theorem proportion_le [Nonempty Y] (h : Mostly δ fun y => ¬ p y) :
    proportion {y | p y} ≤ δ := by
  have hpos : (0 : ℝ) < Nat.card Y := Nat.cast_pos.mpr Nat.card_pos
  unfold Mostly at h
  rw [setOf_not_not] at h
  unfold proportion
  rw [div_le_iff₀ hpos]
  exact h

end Finite

section Fintype

variable {Y : Type*} [Fintype Y] {δ : ℝ} {p : Y → Prop}

omit [Fintype Y] in
theorem ncard_eq_card {E : Finset Y} (hE : ∀ y, y ∈ E ↔ ¬ p y) : {y | ¬ p y}.ncard = E.card := by
  have h : ({y | ¬ p y} : Set Y) = (E : Set Y) :=
    Set.ext fun y => (Finset.mem_coe.trans (hE y)).symm
  rw [h, Set.ncard_coe_finset]

/-- `Mostly` in terms of the finite set of exceptions. -/
theorem iff_card {E : Finset Y} (hE : ∀ y, y ∈ E ↔ ¬ p y) :
    Mostly δ p ↔ (E.card : ℝ) ≤ δ * Fintype.card Y := by
  unfold Mostly
  rw [ncard_eq_card hE, Nat.card_eq_fintype_card]

end Fintype

end Mostly

/-- The finite set of all points with a given property. -/
theorem exists_finset {Y : Type*} [Fintype Y] (p : Y → Prop) : ∃ E : Finset Y, ∀ y, y ∈ E ↔ p y := by
  classical
  exact ⟨Finset.univ.filter p, fun y => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))⟩

/-- **Almost permutations.** If `f` has an approximate right inverse, then `f` agrees at most points with a
permutation. -/
theorem exists_perm_mostly {Y : Type*} [Finite Y] {δ : ℝ} (f f' : Y → Y)
    (h : Mostly δ fun y => f (f' y) = y) :
    ∃ σ : Equiv.Perm Y, Mostly δ fun y => f y = σ y := by
  classical
  have := Fintype.ofFinite Y
  obtain ⟨S, hS⟩ := exists_finset fun y => f (f' y) = y
  obtain ⟨T, hT⟩ : ∃ T : Finset Y, T = S.image f' := ⟨_, rfl⟩
  have hinj : Set.InjOn f (T : Set Y) := by
    intro a ha b hb hab
    rw [hT] at ha hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    rw [(hS y).mp hy, (hS z).mp hz] at hab
    rw [hab]
  have hcard : T.card = S.card := by
    rw [hT]
    refine Finset.card_image_of_injOn fun y hy z hz hyz => ?_
    rw [← (hS y).mp (Finset.mem_coe.mp hy), ← (hS z).mp (Finset.mem_coe.mp hz)]
    exact congrArg f hyz
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Y) (β := Y)
    (t := (Finset.univ : Finset Y)) Finset.card_univ.symm (s := T) (f := f)
    (Finset.subset_univ _) hinj
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm Y, ∀ y, σ y = (g y : Y) :=
    ⟨g.trans (Equiv.subtypeUnivEquiv fun y => Finset.mem_univ y), fun _ => rfl⟩
  refine ⟨σ, ?_⟩
  obtain ⟨E, hE⟩ := exists_finset fun y => ¬ f y = σ y
  obtain ⟨E', hE'⟩ := exists_finset fun y => ¬ f (f' y) = y
  have hle : E.card ≤ E'.card := by
    have h1 : E ⊆ Tᶜ := fun y hy => Finset.mem_compl.mpr fun hyT =>
      (hE y).mp hy ((hg y hyT).symm.trans (hσ y).symm)
    have h2 : E' = Sᶜ := Finset.ext fun y => by
      rw [hE' y, Finset.mem_compl, hS y]
    calc E.card ≤ Tᶜ.card := Finset.card_le_card h1
      _ = E'.card := by rw [h2, Finset.card_compl, Finset.card_compl, hcard]
  rw [Mostly.iff_card hE]
  exact le_trans (Nat.cast_le.mpr hle) ((Mostly.iff_card hE').mp h)

end KambitesQuestion54
