/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.ClusterExpansion.Gas
public import ColdIsingPlusStart.ClusterExpansion.LinkedSets
public import ColdIsingPlusStart.Ising.Grid

/-!
# Contours of the Ising model in every dimension `d ≥ 2`

A plaquette is given by the pair of neighbours in `ℤ^d` that it separates: `(u, i)` is the
plaquette between `u` and `u + eᵢ`.  Two plaquettes are *near* if they belong to one unit square of
the lattice, that is, if they have a common face of dimension `d - 2`.

Sets of sites and sets of plaquettes are treated as functions with values in `ZMod 2`.  The
boundary of a function `f` on the sites is `bd f (u, i) = f u + f (u + eᵢ)`.  A set of plaquettes
is *closed* if it has an even number of elements in each unit square.

* `exists_filling`, `bdry_injective`: a finite closed set of plaquettes is the boundary of exactly
  one finite set of sites.
* `closed_iff_parts`: a finite set of plaquettes is closed if and only if its components are.
* `sum_far`, `sum_eq_Z`: let `Λ` be a finite set of sites such that from each site outside `Λ` a
  straight line leads to infinity outside `Λ`.  Then the Ising model in `Λ` with equal spins outside
  is the gas of the contours in `Λ`: the sum of `exp (-β * #∂V)` over the `V ⊆ Λ` is the partition
  function of the gas with the weights `exp (-β * #Γ)`, in which near contours are incompatible.
  The same holds if only contours far from given plaquettes are admitted.
* `sum_split`, `sum_interfaces`: with a boundary condition that does not change along these lines, a
  configuration is an interface together with contours that are far from it.

The weight is `exp (-β * k)`, where `k` is the number of unequal pairs.  So `β` is twice the inverse
temperature of the papers in which the weight is `exp (β * ∑ σ u σ v)`, with spins `1` and `-1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Contours

open LinkedSets

/-! ## 1. Functions with values in `ZMod 2` -/

section Two

theorem two_eq_zero : (2 : ZMod 2) = 0 := by decide

theorem one_ne : (1 : ZMod 2) ≠ 0 := by decide

theorem eq_one_of_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

theorem eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  linear_combination h - y * two_eq_zero

variable {α : Type*} [DecidableEq α]

/-- The indicator function of a finite set. -/
def ind (A : Finset α) (a : α) : ZMod 2 :=
  if a ∈ A then 1 else 0

theorem ind_of_mem {A : Finset α} {a : α} (h : a ∈ A) : ind A a = 1 := ite_eq_left h

theorem ind_of_notMem {A : Finset α} {a : α} (h : a ∉ A) : ind A a = 0 := ite_eq_right h

theorem ind_ne_zero {A : Finset α} {a : α} : ind A a ≠ 0 ↔ a ∈ A := by
  constructor
  · intro h
    by_contra h'
    exact h (ind_of_notMem h')
  · intro h
    rw [ind_of_mem h]
    exact one_ne

theorem eq_ind {A : Finset α} {f : α → ZMod 2} (h : ∀ a, a ∈ A ↔ f a ≠ 0) (a : α) :
    ind A a = f a := by
  by_cases ha : a ∈ A
  · rw [ind_of_mem ha, eq_one_of_ne_zero _ ((h a).1 ha)]
  · rw [ind_of_notMem ha]
    by_contra hne
    exact ha ((h a).2 (Ne.symm hne))

theorem ext_ind {A B : Finset α} (h : ∀ a, ind A a = ind B a) : A = B :=
  Finset.ext fun a ↦ by rw [← ind_ne_zero, h a, ind_ne_zero]

theorem ind_symmDiff (A B : Finset α) (a : α) : ind (symmDiff A B) a = ind A a + ind B a := by
  by_cases hA : a ∈ A
  · by_cases hB : a ∈ B
    · have h : a ∉ symmDiff A B := fun h ↦
        (Finset.mem_symmDiff.1 h).elim (fun h' ↦ h'.2 hB) fun h' ↦ h'.2 hA
      have e : (0 : ZMod 2) = 1 + 1 := by decide
      rw [ind_of_notMem h, ind_of_mem hA, ind_of_mem hB, e]
    · rw [ind_of_mem (Finset.mem_symmDiff.2 (Or.inl ⟨hA, hB⟩)), ind_of_mem hA, ind_of_notMem hB,
        add_zero]
  · by_cases hB : a ∈ B
    · rw [ind_of_mem (Finset.mem_symmDiff.2 (Or.inr ⟨hB, hA⟩)), ind_of_notMem hA, ind_of_mem hB,
        zero_add]
    · have h : a ∉ symmDiff A B := fun h ↦
        (Finset.mem_symmDiff.1 h).elim (fun h' ↦ hA h'.1) fun h' ↦ hB h'.1
      rw [ind_of_notMem h, ind_of_notMem hA, ind_of_notMem hB, add_zero]

end Two

variable {d : ℕ}

/-! ## 2. Boundaries -/

section Boundary

/-- The boundary of a function on the sites. -/
def bd (f : Site d → ZMod 2) (b : Bond d) : ZMod 2 :=
  f b.1 + f (b.1 + (Pi.single b.2 1 : Site d))

theorem bd_eq_grad (f : Site d → ZMod 2) (b : Bond d) : bd f b = grad f b := by
  unfold bd grad
  linear_combination f b.1 * two_eq_zero

theorem closed_bd (f : Site d → ZMod 2) : Closed (bd f) := by
  have e : bd f = grad f := funext (bd_eq_grad f)
  rw [e]
  exact closed_grad f

/-- The plaquettes between `V` and its complement. -/
def bdry (V : Finset (Site d)) : Finset (Bond d) :=
  (touching V).filter fun b ↦ bd (ind V) b ≠ 0

theorem mem_bdry {V : Finset (Site d)} {b : Bond d} : b ∈ bdry V ↔ bd (ind V) b ≠ 0 := by
  unfold bdry
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨mem_touching.2 ?_, h⟩⟩
  by_contra hcon
  rw [not_or] at hcon
  refine h ?_
  unfold bd
  rw [ind_of_notMem hcon.1, ind_of_notMem hcon.2, add_zero]

theorem ind_bdry (V : Finset (Site d)) (b : Bond d) : ind (bdry V) b = bd (ind V) b :=
  eq_ind (fun _ ↦ mem_bdry) b

/-- One of the two sites of a plaquette in the boundary belongs to the set. -/
theorem mem_or_mem {V : Finset (Site d)} {b : Bond d} (h : b ∈ bdry V) :
    b.1 ∈ V ∨ b.1 + (Pi.single b.2 1 : Site d) ∈ V := by
  unfold bdry at h
  exact mem_touching.1 (Finset.mem_filter.1 h).1

theorem closed_bdry (V : Finset (Site d)) : Closed (ind (bdry V)) := by
  have e : ind (bdry V) = bd (ind V) := funext (ind_bdry V)
  rw [e]
  exact closed_bd _

end Boundary

/-! ## 3. Filling a closed set -/

section Filling

/-- **A finite closed set of plaquettes is the boundary of a finite set of sites**, if `d ≥ 2`. -/
theorem exists_filling (hd : 2 ≤ d) {B : Finset (Bond d)} (hB : Closed (ind B)) :
    ∃ V : Finset (Site d), bdry V = B := by
  obtain ⟨p, hp⟩ := exists_potential hd (fun _ hb ↦ ind_of_notMem hb) hB
  refine ⟨p.support, ext_ind fun b ↦ ?_⟩
  have e : ind p.support = p := funext (eq_ind fun _ ↦ Finsupp.mem_support_iff)
  rw [ind_bdry, e, bd_eq_grad]
  exact hp b

/-- **The filling is unique.** -/
theorem bdry_injective (hd : 1 ≤ d) {V W : Finset (Site d)} (h : bdry V = bdry W) : V = W := by
  refine ext_ind fun x ↦ sub_eq_zero.1 ?_
  refine eq_zero_of_grad hd (f := fun x ↦ ind V x - ind W x) (S := V ∪ W) (fun y hy ↦ ?_)
    (fun b ↦ ?_) x
  · rw [Finset.mem_union, not_or] at hy
    rw [ind_of_notMem hy.1, ind_of_notMem hy.2, sub_zero]
  · have h₁ : grad (ind V) b = grad (ind W) b := by
      rw [← bd_eq_grad, ← bd_eq_grad, ← ind_bdry, ← ind_bdry, h]
    unfold grad at h₁
    change ind V (b.1 + (Pi.single b.2 1 : Site d)) - ind W (b.1 + (Pi.single b.2 1 : Site d)) -
      (ind V b.1 - ind W b.1) = 0
    linear_combination h₁

end Filling

/-! ## 4. Near plaquettes, and components -/

section Near

/-- The four plaquettes of a unit square of the lattice. -/
def square (u : Site d) (i j : Fin d) : Finset (Bond d) :=
  {(u, i), (u + (Pi.single i 1 : Site d), j), (u, j), (u + (Pi.single j 1 : Site d), i)}

theorem mem_square {u : Site d} {i j : Fin d} {b : Bond d} : b ∈ square u i j ↔
    b = (u, i) ∨ b = (u + (Pi.single i 1 : Site d), j) ∨ b = (u, j) ∨
      b = (u + (Pi.single j 1 : Site d), i) := by
  unfold square
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

theorem square_comm {u : Site d} {i j : Fin d} {b : Bond d} (h : b ∈ square u i j) :
    b ∈ square u j i := by
  rcases mem_square.1 h with h | h | h | h
  · exact mem_square.2 (Or.inr (Or.inr (Or.inl h)))
  · exact mem_square.2 (Or.inr (Or.inr (Or.inr h)))
  · exact mem_square.2 (Or.inl h)
  · exact mem_square.2 (Or.inr (Or.inl h))

/-- The plaquettes near `b`, itself included. -/
def near (b : Bond d) : Finset (Bond d) :=
  (Finset.univ.erase b.2).biUnion fun j ↦
    square b.1 b.2 j ∪ square (b.1 - (Pi.single j 1 : Site d)) b.2 j

theorem mem_near {b b' : Bond d} : b' ∈ near b ↔
    ∃ (u : Site d) (i j : Fin d), i ≠ j ∧ b ∈ square u i j ∧ b' ∈ square u i j := by
  unfold near
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, h⟩
    have hj' : b.2 ≠ j := (Finset.mem_erase.1 hj).1.symm
    rcases Finset.mem_union.1 h with h | h
    · exact ⟨b.1, b.2, j, hj', mem_square.2 (Or.inl rfl), h⟩
    · refine ⟨_, b.2, j, hj', mem_square.2 (Or.inr (Or.inr (Or.inr ?_))), h⟩
      rw [sub_add_cancel]
  · rintro ⟨u, i, j, hij, h, h'⟩
    rcases mem_square.1 h with e | e | e | e
    · refine ⟨j, Finset.mem_erase.2 ⟨?_, Finset.mem_univ j⟩, Finset.mem_union_left _ ?_⟩
      · rw [e]
        exact hij.symm
      · rw [e]
        exact h'
    · refine ⟨i, Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩, Finset.mem_union_right _ ?_⟩
      · rw [e]
        exact hij
      · rw [e]
        change b' ∈ square (u + (Pi.single i 1 : Site d) - (Pi.single i 1 : Site d)) j i
        rw [add_sub_cancel_right]
        exact square_comm h'
    · refine ⟨i, Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩, Finset.mem_union_left _ ?_⟩
      · rw [e]
        exact hij
      · rw [e]
        exact square_comm h'
    · refine ⟨j, Finset.mem_erase.2 ⟨?_, Finset.mem_univ j⟩, Finset.mem_union_right _ ?_⟩
      · rw [e]
        exact hij.symm
      · rw [e]
        change b' ∈ square (u + (Pi.single j 1 : Site d) - (Pi.single j 1 : Site d)) i j
        rw [add_sub_cancel_right]
        exact h'

theorem near_symm (b b' : Bond d) (h : b' ∈ near b) : b ∈ near b' := by
  obtain ⟨u, i, j, hij, h₁, h₂⟩ := mem_near.1 h
  exact mem_near.2 ⟨u, i, j, hij, h₂, h₁⟩

theorem near_refl (hd : 2 ≤ d) (b : Bond d) : b ∈ near b := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne b.2
  exact mem_near.2 ⟨b.1, b.2, j, hj.symm, mem_square.2 (Or.inl rfl), mem_square.2 (Or.inl rfl)⟩

/-- At most `8 * d` plaquettes are near a given one. -/
theorem card_near_le (b : Bond d) : (near b).card ≤ 8 * d := by
  have h₁ : ∀ (u : Site d) (i j : Fin d), (square u i j).card ≤ 4 := fun u i j ↦ Finset.card_le_four
  unfold near
  refine (Finset.card_biUnion_le_card_mul _ _ 8 fun j _ ↦ ?_).trans ?_
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h₁ _ _ _) (h₁ _ _ _))
  · rw [mul_comm]
    refine Nat.mul_le_mul_left 8 ?_
    exact (Finset.card_le_univ _).trans (Fintype.card_fin d).le

/-- It is enough to look at the squares with two different directions. -/
theorem closed_iff {g : Bond d → ZMod 2} : Closed g ↔ ∀ (u : Site d) (i j : Fin d), i ≠ j →
    g (u, i) + g (u + (Pi.single i 1 : Site d), j) =
      g (u, j) + g (u + (Pi.single j 1 : Site d), i) := by
  refine ⟨fun h u i j _ ↦ h u i j, fun h u i j ↦ ?_⟩
  by_cases hij : i = j
  · rw [hij]
  · exact h u i j hij

/-- `A` is a finite union of components of the set of the plaquettes with `g ≠ 0`. -/
def Isolated (g : Bond d → ZMod 2) (A : Finset (Bond d)) : Prop :=
  ∀ a ∈ A, g a ≠ 0 ∧ ∀ b ∈ near a, b ∉ A → g b = 0

/-- An isolated part of a closed set is closed. -/
theorem closed_isolated {g : Bond d → ZMod 2} (hg : Closed g) {A : Finset (Bond d)}
    (hA : Isolated g A) : Closed (ind A) := by
  refine closed_iff.2 fun u i j hij ↦ ?_
  by_cases hm : ∃ a ∈ A, a ∈ square u i j
  · obtain ⟨a, ha, ha'⟩ := hm
    have h₁ : ∀ b ∈ square u i j, ind A b = g b := by
      intro b hb
      by_cases hbA : b ∈ A
      · rw [ind_of_mem hbA, eq_one_of_ne_zero _ (hA b hbA).1]
      · rw [ind_of_notMem hbA, (hA a ha).2 b (mem_near.2 ⟨u, i, j, hij, ha', hb⟩) hbA]
    rw [h₁ _ (mem_square.2 (Or.inl rfl)), h₁ _ (mem_square.2 (Or.inr (Or.inl rfl))),
      h₁ _ (mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))),
      h₁ _ (mem_square.2 (Or.inr (Or.inr (Or.inr rfl))))]
    exact hg u i j
  · have h₀ : ∀ b ∈ square u i j, ind A b = 0 := fun b hb ↦
      ind_of_notMem fun hbA ↦ hm ⟨b, hbA, hb⟩
    rw [h₀ _ (mem_square.2 (Or.inl rfl)), h₀ _ (mem_square.2 (Or.inr (Or.inl rfl))),
      h₀ _ (mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))),
      h₀ _ (mem_square.2 (Or.inr (Or.inr (Or.inr rfl))))]

/-- In a unit square that meets the component `A`, there is no other plaquette of the set. -/
theorem ind_part {A B : Finset (Bond d)} (hA : A ∈ parts near B) {u : Site d} {i j : Fin d}
    (hij : i ≠ j) {a b : Bond d} (ha : a ∈ A) (ha' : a ∈ square u i j) (hb : b ∈ square u i j) :
    ind A b = ind B b := by
  have h := mem_parts.1 hA
  by_cases hbA : b ∈ A
  · rw [ind_of_mem hbA, ind_of_mem (h.1 hbA)]
  · have hbB : b ∉ B := fun hbB ↦ h.2.2.2 a ha b (Finset.mem_sdiff.2 ⟨hbB, hbA⟩)
      (mem_near.2 ⟨u, i, j, hij, ha', hb⟩)
    rw [ind_of_notMem hbA, ind_of_notMem hbB]

/-- **A finite set of plaquettes is closed if and only if its components are.** -/
theorem closed_iff_parts {B : Finset (Bond d)} :
    Closed (ind B) ↔ ∀ A ∈ parts near B, Closed (ind A) := by
  constructor
  · intro h A hA
    have hA' := mem_parts.1 hA
    exact closed_isolated h fun a ha ↦ ⟨ind_ne_zero.2 (hA'.1 ha), fun b hb hbA ↦
      ind_of_notMem fun hbB ↦ hA'.2.2.2 a ha b (Finset.mem_sdiff.2 ⟨hbB, hbA⟩) hb⟩
  · intro h
    refine closed_iff.2 fun u i j hij ↦ ?_
    by_cases hm : ∃ a ∈ B, a ∈ square u i j
    · obtain ⟨a, haB, ha'⟩ := hm
      obtain ⟨A, hA, ha⟩ := exists_part near_symm haB
      rw [← ind_part hA hij ha ha' (mem_square.2 (Or.inl rfl)),
        ← ind_part hA hij ha ha' (mem_square.2 (Or.inr (Or.inl rfl))),
        ← ind_part hA hij ha ha' (mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))),
        ← ind_part hA hij ha ha' (mem_square.2 (Or.inr (Or.inr (Or.inr rfl))))]
      exact h A hA u i j
    · have h₀ : ∀ b ∈ square u i j, ind B b = 0 := fun b hb ↦
        ind_of_notMem fun hbB ↦ hm ⟨b, hbB, hb⟩
      rw [h₀ _ (mem_square.2 (Or.inl rfl)), h₀ _ (mem_square.2 (Or.inr (Or.inl rfl))),
        h₀ _ (mem_square.2 (Or.inr (Or.inr (Or.inl rfl)))),
        h₀ _ (mem_square.2 (Or.inr (Or.inr (Or.inr rfl))))]

end Near

/-! ## 5. Contours far from a given set of plaquettes -/

section Gas

/-- If each plaquette of the boundary of `V` touches `Λ` or belongs to the boundary condition, then
`V` is contained in `Λ`: no closed surface surrounds a site outside `Λ`. -/
theorem subset_of_touch {η : Site d → ZMod 2} {Λ V : Finset (Site d)} (hΛ : Escapes η Λ)
    (h : ∀ b ∈ bdry V, b.1 ∈ Λ ∨ b.1 + (Pi.single b.2 1 : Site d) ∈ Λ ∨ bd η b ≠ 0) : V ⊆ Λ := by
  intro x hx
  by_contra hxΛ
  refine ind_ne_zero.2 hx (zero_outside hΛ (p := ind V) (S := V) (fun y hy ↦ ind_of_notMem hy)
    (fun y i hy hy' he ↦ ?_) hxΛ)
  refine eq_of_add_eq_zero ?_
  by_contra hne
  rcases h (y, i) (mem_bdry.2 hne) with h₁ | h₁ | h₁
  · exact hy h₁
  · exact hy' h₁
  · refine h₁ ?_
    change η y + η (y + (Pi.single i 1 : Site d)) = 0
    rw [← he, ← two_mul, two_eq_zero, zero_mul]

open scoped Classical in
/-- The contours in `Λ`: the connected boundaries of subsets of `Λ`. -/
noncomputable def contours (Λ : Finset (Site d)) : Finset (Finset (Bond d)) :=
  (Λ.powerset.image bdry).filter fun Γ ↦ Γ.Nonempty ∧ Linked near Γ

open scoped Classical in
theorem mem_contours {Λ : Finset (Site d)} {Γ : Finset (Bond d)} : Γ ∈ contours Λ ↔
    (∃ V ⊆ Λ, bdry V = Γ) ∧ Γ.Nonempty ∧ Linked near Γ := by
  unfold contours
  rw [Finset.mem_filter, Finset.mem_image]
  refine and_congr_left fun _ ↦ ?_
  exact ⟨fun ⟨V, hV, h⟩ ↦ ⟨V, Finset.mem_powerset.1 hV, h⟩,
    fun ⟨V, hV, h⟩ ↦ ⟨V, Finset.mem_powerset.2 hV, h⟩⟩

/-- Two sets of plaquettes are incompatible if they contain near plaquettes. -/
def Touch (A B : Finset (Bond d)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, b ∈ near a

instance : DecidableRel (Touch (d := d)) := fun A B ↦
  inferInstanceAs (Decidable (∃ a ∈ A, ∃ b ∈ B, b ∈ near a))

theorem touch_symm (A B : Finset (Bond d)) (h : Touch A B) : Touch B A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, near_symm a b hab⟩

theorem not_touch {A B : Finset (Bond d)} : ¬ Touch A B ↔ Apart near A B :=
  ⟨fun h a ha b hb hab ↦ h ⟨a, ha, b, hb, hab⟩, fun h ⟨a, ha, b, hb, hab⟩ ↦ h a ha b hb hab⟩

/-- The components of the boundary of a subset of `Λ` are contours in `Λ`. -/
theorem parts_subset_contours (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ V : Finset (Site d)}
    (hΛ : Escapes η Λ) (hV : V ⊆ Λ) : parts near (bdry V) ⊆ contours Λ := by
  intro A hA
  have h := mem_parts.1 hA
  obtain ⟨W, hW⟩ := exists_filling hd (closed_iff_parts.1 (closed_bdry V) A hA)
  refine mem_contours.2 ⟨⟨W, subset_of_touch hΛ fun b hb ↦ ?_, hW⟩, h.2.1, h.2.2.1⟩
  rw [hW] at hb
  exact (mem_or_mem (h.1 hb)).imp (fun h' ↦ hV h') fun h' ↦ Or.inl (hV h')

/-- No plaquette of `A` is near a plaquette where `g` is not zero. -/
def Far (g : Bond d → ZMod 2) (A : Finset (Bond d)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ near a, g b = 0

open scoped Classical in
/-- **The gas of the contours that are far from given plaquettes.**  The boundaries that are far
from the plaquettes with `g ≠ 0` are the compatible families of contours with this property. -/
theorem sum_far (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ : Finset (Site d)} (hΛ : Escapes η Λ)
    (g : Bond d → ZMod 2) (β : ℝ) :
    ∑ V ∈ Λ.powerset.filter (fun V ↦ Far g (bdry V)), Real.exp (-β * (bdry V).card) =
      PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card))
        ((contours Λ).filter fun Γ ↦ Far g Γ) := by
  have hr := near_refl hd
  unfold PolymerGas.Z PolymerGas.wt
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun V _ ↦ parts near (bdry V)) (fun V hV ↦ ?_) (fun V _ W _ h ↦ ?_)
    (fun X hX ↦ ?_) fun V _ ↦ ?_
  · have hV' := Finset.mem_filter.1 hV
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun A hA ↦ Finset.mem_filter.2
      ⟨parts_subset_contours hd hΛ (Finset.mem_powerset.1 hV'.1) hA,
        fun a ha ↦ hV'.2 a ((mem_parts.1 hA).1 ha)⟩, fun A hA B hB hne ↦ ?_⟩
    exact not_touch.2 (parts_apart near_symm hA hB hne)
  · have h' : (parts near (bdry V)).biUnion id = (parts near (bdry W)).biUnion id :=
      congrArg (fun F : Finset (Finset (Bond d)) ↦ F.biUnion id) h
    rw [biUnion_parts near_symm, biUnion_parts near_symm] at h'
    exact bdry_injective (one_le_two.trans hd) h'
  · have hX' := Finset.mem_filter.1 hX
    have hc : ∀ A ∈ X, A ∈ contours Λ ∧ Far g A := fun A hA ↦
      Finset.mem_filter.1 (Finset.mem_powerset.1 hX'.1 hA)
    have hparts : parts near (X.biUnion id) = X :=
      parts_biUnion near_symm hr X (fun A hA ↦ (mem_contours.1 (hc A hA).1).2)
        fun A hA B hB hne ↦ not_touch.1 (hX'.2 A hA B hB hne)
    have hclosed : Closed (ind (X.biUnion id)) := by
      refine closed_iff_parts.2 fun A hA ↦ ?_
      rw [hparts] at hA
      obtain ⟨⟨W, _, hW⟩, _⟩ := mem_contours.1 (hc A hA).1
      rw [← hW]
      exact closed_bdry W
    obtain ⟨V, hV⟩ := exists_filling hd hclosed
    refine ⟨V, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (subset_of_touch hΛ fun b hb ↦ ?_),
      fun a ha ↦ ?_⟩, ?_⟩
    · rw [hV] at hb
      obtain ⟨A, hA, hbA⟩ := Finset.mem_biUnion.1 hb
      obtain ⟨⟨W, hWΛ, hW⟩, _⟩ := mem_contours.1 (hc A hA).1
      have hbA' : b ∈ bdry W := by
        rw [hW]
        exact hbA
      exact (mem_or_mem hbA').imp (fun h' ↦ hWΛ h') fun h' ↦ Or.inl (hWΛ h')
    · rw [hV] at ha
      obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
      exact (hc A hA).2 a haA
    · rw [hV]
      exact hparts
  · have hcard : (bdry V).card = ∑ A ∈ parts near (bdry V), A.card := by
      have h₁ : ((parts near (bdry V)).biUnion id).card = ∑ A ∈ parts near (bdry V), A.card := by
        refine Finset.card_biUnion fun A hA B hB hne ↦ Finset.disjoint_left.2 fun b hb hb' ↦ ?_
        exact parts_apart near_symm (Finset.mem_coe.1 hA) (Finset.mem_coe.1 hB) hne b hb b
          hb' (hr b)
      rwa [biUnion_parts near_symm] at h₁
    change Real.exp (-β * (bdry V).card) =
      ∏ Γ ∈ parts near (bdry V), Real.exp (-β * (Γ.card : ℝ))
    rw [hcard, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]

open scoped Classical in
/-- **With equal spins outside, the Ising model in `Λ` is the gas of all contours in `Λ`.** -/
theorem sum_eq_Z (hd : 2 ≤ d) {Λ : Finset (Site d)} (hΛ : Escapes (0 : Site d → ZMod 2) Λ) (β : ℝ) :
    ∑ V ∈ Λ.powerset, Real.exp (-β * (bdry V).card) =
      PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card)) (contours Λ) := by
  have hF : ∀ A : Finset (Bond d), Far (0 : Bond d → ZMod 2) A := fun _ _ _ _ _ ↦ rfl
  have h := sum_far hd hΛ (0 : Bond d → ZMod 2) β
  rwa [Finset.filter_true_of_mem (p := fun V ↦ Far (0 : Bond d → ZMod 2) (bdry V)) fun V _ ↦ hF _,
    Finset.filter_true_of_mem (p := fun Γ ↦ Far (0 : Bond d → ZMod 2) Γ) fun Γ _ ↦ hF Γ] at h

end Gas

/-! ## 6. Boundary conditions: the interface and the contours

The spins are given by a function `σ` with values in `ZMod 2`, and the plaquettes of `σ` are those
where `bd σ` is not zero.  There may be infinitely many.  A configuration with the boundary
condition `η` differs from `η` in a finite set `W ⊆ Λ`; it is `spins η W`.  If no finite set of its
plaquettes is isolated, all its plaquettes belong to infinite components: it consists of an
interface alone. -/

section Interface

/-- The spins `η`, changed in the sites of `W`. -/
def spins (η : Site d → ZMod 2) (W : Finset (Site d)) (x : Site d) : ZMod 2 :=
  η x + ind W x

theorem bd_spins (η : Site d → ZMod 2) (W : Finset (Site d)) (b : Bond d) :
    bd (spins η W) b = bd η b + ind (bdry W) b := by
  rw [ind_bdry]
  unfold bd spins
  ring

theorem spins_spins (η : Site d → ZMod 2) (U V : Finset (Site d)) :
    spins (spins η U) V = spins η (symmDiff U V) := by
  funext x
  unfold spins
  rw [ind_symmDiff, add_assoc]

theorem symmDiff_twice (U V : Finset (Site d)) : symmDiff (symmDiff U V) V = U := by
  refine ext_ind fun x ↦ ?_
  rw [ind_symmDiff, ind_symmDiff]
  linear_combination ind V x * two_eq_zero

theorem spins_twice (η : Site d → ZMod 2) (V : Finset (Site d)) : spins (spins η V) V = η := by
  funext x
  unfold spins
  linear_combination ind V x * two_eq_zero

/-- No finite part of the plaquettes with `g ≠ 0` is isolated. -/
def NoBubble (g : Bond d → ZMod 2) : Prop :=
  ∀ A : Finset (Bond d), Isolated g A → A = ∅

/-- Changing the spins in `V` adds an isolated part if and only if `∂V` is far from the rest. -/
theorem far_iff (hd : 2 ≤ d) {τ : Site d → ZMod 2} {V : Finset (Site d)} :
    Far (bd τ) (bdry V) ↔ Isolated (bd (spins τ V)) (bdry V) := by
  constructor
  · intro h a ha
    refine ⟨?_, fun b hb hbV ↦ ?_⟩
    · rw [bd_spins, h a ha a (near_refl hd a), ind_of_mem ha, zero_add]
      exact one_ne
    · rw [bd_spins, h a ha b hb, ind_of_notMem hbV, add_zero]
  · intro h a ha b hb
    by_cases hbV : b ∈ bdry V
    · have h₁ := eq_one_of_ne_zero _ (h b hbV).1
      rw [bd_spins, ind_of_mem hbV] at h₁
      linear_combination h₁
    · have h₁ := (h a ha).2 b hb hbV
      rwa [bd_spins, ind_of_notMem hbV, add_zero] at h₁

/-- An isolated part stays isolated if something is added that is far away. -/
theorem isolated_spins (hd : 2 ≤ d) {τ : Site d → ZMod 2} {V : Finset (Site d)}
    (hV : Far (bd τ) (bdry V)) {A : Finset (Bond d)} (hA : Isolated (bd τ) A) :
    Isolated (bd (spins τ V)) A := by
  intro a ha
  have haV : a ∉ bdry V := fun h ↦ (hA a ha).1 (hV a h a (near_refl hd a))
  refine ⟨?_, fun b hb hbA ↦ ?_⟩
  · rw [bd_spins, ind_of_notMem haV, add_zero]
    exact (hA a ha).1
  · have hbV : b ∉ bdry V := fun h ↦ (hA a ha).1 (hV b h a (near_symm a b hb))
    rw [bd_spins, ind_of_notMem hbV, add_zero]
    exact (hA a ha).2 b hb hbA

/-- If `τ` has no bubbles, each isolated part of `spins τ V` belongs to `∂V`. -/
theorem isolated_subset (hd : 2 ≤ d) {τ : Site d → ZMod 2} {V : Finset (Site d)}
    (hτ : NoBubble (bd τ)) (hV : Far (bd τ) (bdry V)) {A : Finset (Bond d)}
    (hA : Isolated (bd (spins τ V)) A) : A ⊆ bdry V := by
  refine Finset.sdiff_eq_empty_iff_subset.1 (hτ (A \ bdry V) fun a ha ↦ ?_)
  have ha' := Finset.mem_sdiff.1 ha
  have h := hA a ha'.1
  refine ⟨?_, fun b hb hbA ↦ ?_⟩
  · have h₁ := h.1
    rwa [bd_spins, ind_of_notMem ha'.2, add_zero] at h₁
  · by_cases hbV : b ∈ bdry V
    · exact hV b hbV b (near_refl hd b)
    · have h₁ := h.2 b hb fun hb' ↦ hbA (Finset.mem_sdiff.2 ⟨hb', hbV⟩)
      rwa [bd_spins, ind_of_notMem hbV, add_zero] at h₁

/-- An isolated part of a configuration is the boundary of a set of sites in `Λ`. -/
theorem isolated_filling (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ W : Finset (Site d)}
    (hΛ : Escapes η Λ) (hW : W ⊆ Λ) {A : Finset (Bond d)} (hA : Isolated (bd (spins η W)) A) :
    ∃ V ⊆ Λ, bdry V = A := by
  obtain ⟨V, hV⟩ := exists_filling hd (closed_isolated (closed_bd _) hA)
  refine ⟨V, subset_of_touch hΛ fun b hb ↦ ?_, hV⟩
  rw [hV] at hb
  have h := (hA b hb).1
  rw [bd_spins] at h
  by_cases hbW : b ∈ bdry W
  · exact (mem_or_mem hbW).imp (fun h' ↦ hW h') fun h' ↦ Or.inl (hW h')
  · rw [ind_of_notMem hbW, add_zero] at h
    exact Or.inr (Or.inr h)

open scoped Classical in
/-- Among the isolated parts of a configuration there is a largest one. -/
theorem exists_max (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ W : Finset (Site d)} (hΛ : Escapes η Λ)
    (hW : W ⊆ Λ) : ∃ V ⊆ Λ, Isolated (bd (spins η W)) (bdry V) ∧
      ∀ A, Isolated (bd (spins η W)) A → A ⊆ bdry V := by
  obtain ⟨M, hM⟩ : ∃ M : Finset (Bond d), M =
    (Λ.powerset.filter fun V ↦ Isolated (bd (spins η W)) (bdry V)).biUnion bdry := ⟨_, rfl⟩
  have hmax : ∀ A, Isolated (bd (spins η W)) A → A ⊆ M := by
    intro A hA
    obtain ⟨V, hV, hVA⟩ := isolated_filling hd hΛ hW hA
    rw [hM, ← hVA]
    refine Finset.subset_biUnion_of_mem bdry
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hV, ?_⟩)
    rw [hVA]
    exact hA
  have hiso : Isolated (bd (spins η W)) M := by
    intro a ha
    rw [hM] at ha
    obtain ⟨V, hV, haV⟩ := Finset.mem_biUnion.1 ha
    have hV' := (Finset.mem_filter.1 hV).2
    exact ⟨(hV' a haV).1, fun b hb hbM ↦ (hV' a haV).2 b hb fun hbV ↦ hbM (hmax _ hV' hbV)⟩
  obtain ⟨V, hV, hVM⟩ := isolated_filling hd hΛ hW hiso
  refine ⟨V, hV, ?_, fun A hA ↦ ?_⟩
  · rw [hVM]
    exact hiso
  · rw [hVM]
    exact hmax A hA

open scoped Classical in
/-- **A configuration is an interface together with contours that are far from it.**  Each `W ⊆ Λ`
is in exactly one way `symmDiff U V`, where `spins η U` has no bubbles and `∂V` is far from its
plaquettes. -/
theorem sum_split (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ : Finset (Site d)} (hΛ : Escapes η Λ)
    (F : Finset (Site d) → ℝ) :
    ∑ W ∈ Λ.powerset, F W = ∑ U ∈ Λ.powerset.filter (fun U ↦ NoBubble (bd (spins η U))),
      ∑ V ∈ Λ.powerset.filter (fun V ↦ Far (bd (spins η U)) (bdry V)), F (symmDiff U V) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ ↦ symmDiff p.1 p.2) (fun p hp ↦ ?_) (fun p hp q hq h ↦ ?_)
    (fun W hW ↦ ?_) fun p _ ↦ rfl
  · have hp' := Finset.mem_sigma.1 hp
    have h₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 hp'.1).1
    have h₂ := Finset.mem_powerset.1 (Finset.mem_filter.1 hp'.2).1
    refine Finset.mem_powerset.2 fun x hx ↦ ?_
    rcases Finset.mem_symmDiff.1 hx with h | h
    · exact h₁ h.1
    · exact h₂ h.1
  · obtain ⟨U, V⟩ := p
    obtain ⟨U', V'⟩ := q
    have hp' := Finset.mem_sigma.1 hp
    have hq' := Finset.mem_sigma.1 hq
    have hU : NoBubble (bd (spins η U)) := (Finset.mem_filter.1 hp'.1).2
    have hU' : NoBubble (bd (spins η U')) := (Finset.mem_filter.1 hq'.1).2
    have hV : Far (bd (spins η U)) (bdry V) := (Finset.mem_filter.1 hp'.2).2
    have hV' : Far (bd (spins η U')) (bdry V') := (Finset.mem_filter.1 hq'.2).2
    change symmDiff U V = symmDiff U' V' at h
    have hs : spins (spins η U) V = spins (spins η U') V' := by
      rw [spins_spins, spins_spins, h]
    have h₁ : bdry V ⊆ bdry V' := by
      refine isolated_subset hd hU' hV' ?_
      rw [← hs]
      exact (far_iff hd).1 hV
    have h₂ : bdry V' ⊆ bdry V := by
      refine isolated_subset hd hU hV ?_
      rw [hs]
      exact (far_iff hd).1 hV'
    have e : V = V' := bdry_injective (one_le_two.trans hd) (h₁.antisymm h₂)
    subst e
    have e' : U = U' := by
      have h₃ := symmDiff_twice U V
      rw [h, symmDiff_twice] at h₃
      exact h₃.symm
    subst e'
    rfl
  · have hW' := Finset.mem_powerset.1 hW
    obtain ⟨V, hV, hiso, hmax⟩ := exists_max hd hΛ hW'
    have hfar : Far (bd (spins η (symmDiff W V))) (bdry V) := by
      rw [far_iff hd, spins_spins, symmDiff_twice]
      exact hiso
    have hU : symmDiff W V ⊆ Λ := by
      intro x hx
      rcases Finset.mem_symmDiff.1 hx with h | h
      · exact hW' h.1
      · exact hV h.1
    refine ⟨⟨symmDiff W V, V⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 hU, fun A hA ↦ ?_⟩, Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 hV, hfar⟩⟩, symmDiff_twice W V⟩
    have hA' := isolated_spins hd hfar hA
    rw [spins_spins, symmDiff_twice] at hA'
    refine Finset.eq_empty_of_forall_notMem fun a ha ↦ (hA a ha).1 ?_
    exact hfar a (hmax A hA' ha) a (near_refl hd a)

/-- The number of plaquettes of `spins η W` that touch `Λ`. -/
def cost (η : Site d → ZMod 2) (Λ W : Finset (Site d)) : ℕ :=
  ((touching Λ).filter fun b ↦ bd (spins η W) b ≠ 0).card

theorem cost_symmDiff (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ U V : Finset (Site d)} (hV : V ⊆ Λ)
    (h : Far (bd (spins η U)) (bdry V)) :
    cost η Λ (symmDiff U V) = cost η Λ U + (bdry V).card := by
  unfold cost
  refine Eq.trans ?_ (Finset.card_union_eq_card_add_card.2 ?_)
  · refine congrArg Finset.card (Finset.ext fun b ↦ ?_)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, ← spins_spins, bd_spins]
    by_cases hb : b ∈ bdry V
    · refine ⟨fun _ ↦ Or.inr hb, fun _ ↦ ⟨?_, ?_⟩⟩
      · exact mem_touching.2 ((mem_or_mem hb).imp (fun h' ↦ hV h') fun h' ↦ hV h')
      · rw [h b hb b (near_refl hd b), ind_of_mem hb, zero_add]
        exact one_ne
    · rw [ind_of_notMem hb, add_zero]
      exact ⟨Or.inl, fun h' ↦ h'.resolve_right hb⟩
  · refine Finset.disjoint_left.2 fun b hb hb' ↦ ?_
    exact (Finset.mem_filter.1 hb).2 (h b hb' b (near_refl hd b))

open scoped Classical in
/-- **The weight of all configurations that contain `spins η U`**, that is, those that arise from it
by adding contours far from it.  Here `spins η U` may have bubbles. -/
theorem sum_given (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ : Finset (Site d)} (hΛ : Escapes η Λ)
    (U : Finset (Site d)) (β : ℝ) :
    ∑ V ∈ Λ.powerset.filter (fun V ↦ Far (bd (spins η U)) (bdry V)),
        Real.exp (-β * cost η Λ (symmDiff U V)) =
      Real.exp (-β * cost η Λ U) *
        PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card))
          ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) := by
  rw [← sum_far hd hΛ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hV' := Finset.mem_filter.1 hV
  rw [cost_symmDiff hd (Finset.mem_powerset.1 hV'.1) hV'.2, Nat.cast_add, mul_add, Real.exp_add]

open scoped Classical in
/-- **The partition function as a sum over the interfaces.** -/
theorem sum_interfaces (hd : 2 ≤ d) {η : Site d → ZMod 2} {Λ : Finset (Site d)} (hΛ : Escapes η Λ)
    (β : ℝ) : ∑ W ∈ Λ.powerset, Real.exp (-β * cost η Λ W) =
      ∑ U ∈ Λ.powerset.filter (fun U ↦ NoBubble (bd (spins η U))), Real.exp (-β * cost η Λ U) *
        PolymerGas.Z Touch (fun Γ : Finset (Bond d) ↦ Real.exp (-β * Γ.card))
          ((contours Λ).filter fun Γ ↦ Far (bd (spins η U)) Γ) := by
  rw [sum_split hd hΛ]
  exact Finset.sum_congr rfl fun U _ ↦ sum_given hd hΛ U β

end Interface

end Contours
