/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BelegradekQuestion82.Extension
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.HNNExtension

/-!
# The tree of an HNN extension with cyclic edge groups

`hnnTree` gives the data `TreeData` for the action of an HNN extension
`⟨G, t | t a t⁻¹ = φ a, a ∈ A⟩` on its Bass-Serre tree, when both edge groups are cyclic. The tree
itself is not constructed: the first step from the base vertex to its image under `k` is read off a
reduced word `y t^u x₁ …` for `k`. It is the element `y` if there is no further letter, and the edge
`(u, y H)` otherwise, where `H` is one of the two edge groups. By Britton's lemma (in the form
`HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq` of Mathlib) it does not depend on the word.
-/

@[expose] public section

set_option autoImplicit false

namespace BelegradekQuestion82

open HNNExtension HNNExtension.NormalWord

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

/-- The edges at the base vertex: a sign and a coset of the edge group. -/
abbrev Edge (A B : Subgroup G) : Type _ :=
  Σ u : ℤˣ, G ⧸ toSubgroup A B (-u)

/-- The product of the letters `t ^ u * x` of a word. -/
def listProd (l : List (ℤˣ × G)) : HNNExtension G A B φ :=
  (l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod

theorem listProd_nil : listProd φ [] = 1 := rfl

theorem listProd_cons (u : ℤˣ) (x : G) (l : List (ℤˣ × G)) :
    listProd φ ((u, x) :: l) = t ^ (u : ℤ) * of x * listProd φ l := by
  rw [listProd, listProd, List.map_cons, List.prod_cons]

theorem listProd_append (l₁ l₂ : List (ℤˣ × G)) :
    listProd φ (l₁ ++ l₂) = listProd φ l₁ * listProd φ l₂ := by
  rw [listProd, listProd, listProd, List.map_append, List.prod_append]

/-- A list of letters without a pinch. -/
def Red (A B : Subgroup G) (l : List (ℤˣ × G)) : Prop :=
  l.IsChain fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1

/-- The first step of a word with head `y` and letters `l`. -/
def step (A B : Subgroup G) (y : G) : List (ℤˣ × G) → G ⊕ Edge A B
  | [] => Sum.inl y
  | a :: _ => Sum.inr ⟨a.1, QuotientGroup.mk y⟩

/-- Two reduced words for the same element have the same first step. -/
theorem step_congr {y₁ y₂ : G} {l₁ l₂ : List (ℤˣ × G)} (h₁ : Red A B l₁) (h₂ : Red A B l₂)
    (h : of y₁ * listProd φ l₁ = of y₂ * listProd φ l₂) : step A B y₁ l₁ = step A B y₂ l₂ := by
  obtain ⟨h4, h5⟩ := HNNExtension.ReducedWord.map_fst_eq_and_of_prod_eq φ
    (w₁ := ⟨y₁, l₁, h₁⟩) (w₂ := ⟨y₂, l₂, h₂⟩) h
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil =>
      rw [listProd_nil, mul_one, mul_one] at h
      exact congrArg Sum.inl (HNNExtension.of_injective (φ := φ) h)
    | cons b l₂ => simp at h4
  | cons a l₁ =>
    cases l₂ with
    | nil => simp at h4
    | cons b l₂ =>
      obtain ⟨u, x⟩ := a
      obtain ⟨v, z⟩ := b
      have huv : u = v := by simpa using congrArg List.head? h4
      subst huv
      have h6 : y₁⁻¹ * y₂ ∈ toSubgroup A B (-u) := h5 u (by simp)
      exact congrArg (fun q : G ⧸ toSubgroup A B (-u) => (Sum.inr ⟨u, q⟩ : G ⊕ Edge A B))
        (QuotientGroup.eq.2 h6)

theorem exists_word (k : HNNExtension G A B φ) :
    ∃ (y : G) (l : List (ℤˣ × G)), Red A B l ∧ of y * listProd φ l = k := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  let w : HNNExtension.NormalWord d := k • NormalWord.empty
  refine ⟨w.head, w.toList, w.chain, ?_⟩
  have h : w.prod φ = k := by
    rw [NormalWord.prod_smul, NormalWord.prod_empty, mul_one]
  exact h

/-- The first step on the way from the base vertex to its image under `k`. -/
noncomputable def firstStep (k : HNNExtension G A B φ) : G ⊕ Edge A B :=
  step A B (exists_word φ k).choose (exists_word φ k).choose_spec.choose

theorem firstStep_word {y : G} {l : List (ℤˣ × G)} (hl : Red A B l) :
    firstStep φ (of y * listProd φ l) = step A B y l :=
  step_congr φ (exists_word φ (of y * listProd φ l)).choose_spec.choose_spec.1 hl
    (exists_word φ (of y * listProd φ l)).choose_spec.choose_spec.2

theorem red_nil : Red A B [] := List.isChain_nil

/-- Two reduced words can be joined if no pinch arises. -/
theorem red_concat {l l₂ : List (ℤˣ × G)} {u : ℤˣ} {x y : G} (h : Red A B (l ++ [(u, x)]))
    (h₂ : Red A B l₂) (hj : x * y ∈ toSubgroup A B u → ∀ b ∈ l₂.head?, u = b.1) :
    Red A B (l ++ (u, x * y) :: l₂) := by
  obtain ⟨h1, -, h3⟩ := List.isChain_append.1 h
  refine List.isChain_append.2 ⟨h1, List.isChain_cons.2 ⟨fun b hb hm => hj hm b hb, h₂⟩, ?_⟩
  intro a ha b hb
  have h4 := h3 a ha (u, x) (by simp)
  have h5 : (u, x * y) = b := by simpa using hb
  rw [← h5]
  exact h4

/-- The first step for the inverse of a reduced word is its last letter. -/
theorem firstStep_inv (k₀ : G) (l : List (ℤˣ × G)) : ∀ (u : ℤˣ) (x : G),
    Red A B (l ++ [(u, x)]) → firstStep φ (of k₀ * listProd φ (l ++ [(u, x)]))⁻¹ =
      Sum.inr ⟨-u, QuotientGroup.mk x⁻¹⟩ := by
  induction l using List.reverseRecOn with
  | nil =>
    intro u x _
    have h := firstStep_word φ (y := x⁻¹) (l := [(-u, k₀⁻¹)]) (List.isChain_singleton _)
    have e : (of k₀ * listProd φ ([] ++ [(u, x)]))⁻¹ = of x⁻¹ * listProd φ [(-u, k₀⁻¹)] := by
      rw [List.nil_append, listProd_cons, listProd_cons, listProd_nil, Units.val_neg, zpow_neg,
        map_inv, map_inv]
      group
    rw [e, h]
    rfl
  | append_singleton l a ih =>
    intro u x h
    obtain ⟨v, z⟩ := a
    obtain ⟨h1, -, h3⟩ := List.isChain_append.1 h
    have h4 : z ∈ toSubgroup A B v → v = u := h3 (v, z) (by simp) (u, x) (by simp)
    have h5 := ih v z h1
    obtain ⟨y, l₂, hl₂, hw⟩ := exists_word φ (of k₀ * listProd φ (l ++ [(v, z)]))⁻¹
    rw [← hw, firstStep_word φ hl₂] at h5
    cases l₂ with
    | nil => exact absurd h5 (by simp [step])
    | cons b l₃ =>
      obtain ⟨v', z'⟩ := b
      have h6 : (⟨v', QuotientGroup.mk y⟩ : Edge A B) = ⟨-v, QuotientGroup.mk z⁻¹⟩ :=
        Sum.inr.inj h5
      obtain ⟨h7, h8⟩ := Sigma.mk.inj_iff.1 h6
      subst h7
      have h9 := QuotientGroup.eq.1 (eq_of_heq h8)
      rw [neg_neg] at h9
      have hred : Red A B ((-u, y) :: (-v, z') :: l₃) := by
        refine List.isChain_cons.2 ⟨fun b hb hm => ?_, hl₂⟩
        have h10 : (-v, z') = b := by simpa using hb
        rw [← h10]
        by_contra hne
        have h11 : v ≠ u := fun e => hne (by rw [e])
        have h12 : -u = v := by
          rw [Int.units_ne_iff_eq_neg] at h11
          exact h11.symm
        have hm' : y ∈ toSubgroup A B v := by
          rw [← h12]
          exact hm
        have h13 : z ∈ toSubgroup A B v := by
          have h14 := mul_mem hm' h9
          rw [mul_inv_cancel_left] at h14
          exact inv_mem_iff.1 h14
        exact h11 (h4 h13)
      have h15 := firstStep_word φ (y := x⁻¹) hred
      have e : (of k₀ * listProd φ ((l ++ [(v, z)]) ++ [(u, x)]))⁻¹ =
          of x⁻¹ * listProd φ ((-u, y) :: (-v, z') :: l₃) := by
        rw [listProd_append, ← mul_assoc, mul_inv_rev, ← hw, listProd_cons φ (-u),
          listProd_cons φ u, listProd_nil, mul_one, Units.val_neg, zpow_neg, map_inv, mul_inv_rev,
          mul_assoc, mul_assoc]
      rw [e, h15]
      rfl

theorem firstStep_of (a : G) : firstStep φ (of a) = Sum.inl a := by
  have h := firstStep_word φ (y := a) (red_nil (A := A) (B := B))
  rw [listProd_nil, mul_one] at h
  exact h

theorem eq_of_of_firstStep {k : HNNExtension G A B φ} {a : G} (h : firstStep φ k = Sum.inl a) :
    k = of a := by
  obtain ⟨y, l, hl, rfl⟩ := exists_word φ k
  rw [firstStep_word φ hl] at h
  cases l with
  | nil =>
    have h1 : y = a := Sum.inl.inj h
    rw [listProd_nil, mul_one, h1]
  | cons b l => exact absurd h (by simp [step])

theorem firstStep_smul (a : G) (k : HNNExtension G A B φ) :
    firstStep φ (of a * k) = a • firstStep φ k := by
  obtain ⟨y, l, hl, rfl⟩ := exists_word φ k
  rw [← mul_assoc, ← map_mul, firstStep_word φ hl, firstStep_word φ hl]
  cases l with
  | nil => rfl
  | cons b l => rfl

theorem listProd_replicate (u : ℤˣ) (n : ℕ) :
    listProd φ (List.replicate n (u, 1)) = (t ^ (u : ℤ)) ^ n := by
  induction n with
  | zero => rw [List.replicate_zero, listProd_nil, pow_zero]
  | succ n ih => rw [List.replicate_succ, listProd_cons, ih, map_one, mul_one, pow_succ']

theorem firstStep_pow (u : ℤˣ) (n : ℕ) :
    firstStep φ ((t ^ (u : ℤ)) ^ (n + 1)) = Sum.inr ⟨u, QuotientGroup.mk 1⟩ := by
  have hred : Red A B (List.replicate (n + 1) (u, (1 : G))) :=
    List.isChain_replicate_of_rel (n + 1) fun _ => rfl
  have h := firstStep_word φ (y := 1) hred
  rw [listProd_replicate, map_one, one_mul] at h
  exact h

/-- The tree property. -/
theorem firstStep_tree (h g : HNNExtension G A B φ)
    (hh : h ∉ (of : G →* HNNExtension G A B φ).range) :
    firstStep φ g = firstStep φ h ∨ firstStep φ (h⁻¹ * g) = firstStep φ h⁻¹ := by
  obtain ⟨k₀, l₁, hl₁, hk⟩ := exists_word φ h⁻¹
  obtain ⟨y, l₂, hl₂, rfl⟩ := exists_word φ g
  rcases List.eq_nil_or_concat' l₁ with rfl | ⟨l, ⟨u, x⟩, rfl⟩
  · rw [listProd_nil, mul_one] at hk
    exact absurd (inv_mem_iff.1
      (show h⁻¹ ∈ (of : G →* HNNExtension G A B φ).range from ⟨k₀, hk⟩)) hh
  · by_cases hj : x * y ∈ toSubgroup A B u → ∀ b ∈ l₂.head?, u = b.1
    · right
      have e : h⁻¹ * (of y * listProd φ l₂) =
          of k₀ * listProd φ (l ++ (u, x * y) :: l₂) := by
        rw [← hk, listProd_append, listProd_append, listProd_cons, listProd_cons, listProd_nil,
          map_mul]
        group
      rw [e, ← hk, firstStep_word φ (red_concat hl₁ hl₂ hj), firstStep_word φ hl₁]
      cases l with
      | nil => rfl
      | cons a l => rfl
    · left
      rw [Classical.not_imp] at hj
      obtain ⟨hm, hb⟩ := hj
      have hinv := firstStep_inv φ k₀ l u x hl₁
      rw [hk, inv_inv] at hinv
      rw [hinv, firstStep_word φ hl₂]
      cases l₂ with
      | nil => exact absurd (fun b hb' => by simp at hb') hb
      | cons b l₃ =>
        obtain ⟨v, z⟩ := b
        have huv : v ≠ u := fun e => hb fun b hb' => by
          have h1 : (v, z) = b := by simpa using hb'
          rw [← h1, e]
        rw [Int.units_ne_iff_eq_neg] at huv
        subst huv
        have h2 : y⁻¹ * x⁻¹ ∈ toSubgroup A B (- -u) := by
          rw [neg_neg, ← mul_inv_rev]
          exact inv_mem hm
        exact congrArg
          (fun q : G ⧸ toSubgroup A B (- -u) => (Sum.inr ⟨-u, q⟩ : G ⊕ Edge A B))
          (QuotientGroup.eq.2 h2)

/-- The tree data of an HNN extension with cyclic edge groups. The groups `toSubgroup A B (-u)` are
generated by `gen u`. -/
noncomputable def hnnTree (gen : ℤˣ → G)
    (hgen : ∀ u, toSubgroup A B (-u) = Subgroup.zpowers (gen u)) :
    TreeData (of : G →* HNNExtension G A B φ) (Edge A B) where
  E := firstStep φ
  slot e i := e.2.out * gen e.1 ^ i
  E_base := firstStep_of φ
  base_of_E _ _ h := eq_of_of_firstStep φ h
  E_smul := firstStep_smul φ
  tree := firstStep_tree φ
  slot_smul := by
    rintro a ⟨u, q⟩
    have h1 : (a * q.out)⁻¹ * (a • q).out ∈ toSubgroup A B (-u) := by
      refine QuotientGroup.eq.1 ?_
      rw [QuotientGroup.out_eq']
      change a • (QuotientGroup.mk q.out : G ⧸ toSubgroup A B (-u)) = a • q
      rw [QuotientGroup.out_eq']
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((hgen u).le h1)
    refine ⟨m, fun i => ?_⟩
    change (a • q).out * gen u ^ i = a * (q.out * gen u ^ (i + m))
    rw [add_comm i m, zpow_add, hm, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

end BelegradekQuestion82
