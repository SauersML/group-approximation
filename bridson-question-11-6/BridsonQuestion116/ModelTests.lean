/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BridsonQuestion116.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on groups where the answer is known. Nothing here is part of the compared
statements.

* On the integers with the generator `1` the word length is the absolute value.
* The word metric is a metric: it is zero only for equal elements, it is symmetric, and it satisfies the triangle inequality
  (`wordDist_triangle` in `BridsonQuestion116/Coarse.lean`).
* Every finitely generated group is bilipschitz equivalent and quasi-isometric to itself. The trivial group is neither for the
  integers.
* The integers are not swallowable. The group of maps of the line in the proof is.
* The condition that `G` is finitely generated cannot be left out: the group of all sequences of integers is isomorphic to its
  product with the integers.
-/

set_option autoImplicit false

namespace BridsonQuestion116.ModelTests

variable {G : Type*} [Group G]

/-- The generator of the integers, written multiplicatively. -/
def one : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem closure_one : Subgroup.closure {one} = ⊤ := by
  rw [← Subgroup.zpowers_eq_closure]
  refine eq_top_iff.2 fun x _ ↦ Subgroup.mem_zpowers_iff.2 ⟨Multiplicative.toAdd x, ?_⟩
  change Multiplicative.ofAdd (Multiplicative.toAdd x • (1 : ℤ)) =
    Multiplicative.ofAdd (Multiplicative.toAdd x)
  rw [smul_eq_mul, mul_one]

theorem natAbs_prod_le (w : List (Multiplicative ℤ))
    (hw : ∀ a ∈ w, a ∈ ({one} : Set (Multiplicative ℤ)) ∨ a⁻¹ ∈ ({one} : Set (Multiplicative ℤ))) :
    (Multiplicative.toAdd w.prod).natAbs ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    have h1 := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    have h2 : Multiplicative.toAdd a = 1 ∨ Multiplicative.toAdd a = -1 := by
      rcases hw a List.mem_cons_self with h | h
      · exact Or.inl (congrArg Multiplicative.toAdd (Set.mem_singleton_iff.1 h))
      · have h3 : -Multiplicative.toAdd a = 1 :=
          congrArg Multiplicative.toAdd (Set.mem_singleton_iff.1 h)
        exact Or.inr (by omega)
    rw [List.prod_cons, List.length_cons, toAdd_mul]
    omega

/-- On the integers the word length is the absolute value. -/
theorem wordLength_int (n : ℤ) : wordLength {one} (Multiplicative.ofAdd n) = n.natAbs := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · refine Nat.sInf_le ⟨List.replicate m one,
        fun a ha ↦ Or.inl (List.eq_of_mem_replicate ha), ?_, ?_⟩
      · rw [List.prod_replicate]
        change Multiplicative.ofAdd (m • (1 : ℤ)) = Multiplicative.ofAdd (m : ℤ)
        rw [nsmul_eq_mul, mul_one]
      · rw [List.length_replicate, Int.natAbs_natCast]
    · refine Nat.sInf_le ⟨List.replicate m one⁻¹, fun a ha ↦ Or.inr ?_, ?_, ?_⟩
      · rw [List.eq_of_mem_replicate ha, inv_inv]
        exact Set.mem_singleton _
      · rw [List.prod_replicate]
        change Multiplicative.ofAdd (m • (-1 : ℤ)) = Multiplicative.ofAdd (-(m : ℤ))
        rw [nsmul_eq_mul, mul_neg_one]
      · rw [List.length_replicate, Int.natAbs_neg, Int.natAbs_natCast]
  · obtain ⟨w, hw, hp, hl⟩ := exists_word closure_one (Multiplicative.ofAdd n)
    have h := natAbs_prod_le w hw
    rwa [hp, hl, toAdd_ofAdd] at h

/-- The distance of two integers is the absolute value of their difference. -/
theorem wordDist_int (m n : ℤ) :
    wordDist {one} (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) = (n - m).natAbs := by
  rw [← wordLength_int, sub_eq_neg_add]
  rfl

/-- Different elements have positive distance. -/
theorem wordDist_eq_zero {S : Set G} (hS : Subgroup.closure S = ⊤) {x y : G} :
    wordDist S x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨w, -, hp, hl⟩ := exists_word hS (x⁻¹ * y)
    have h0 : w = [] := List.eq_nil_of_length_eq_zero (hl.trans h)
    rw [h0, List.prod_nil] at hp
    exact inv_mul_eq_one.1 hp.symm
  · rintro rfl
    exact wordDist_self S _

theorem wordLength_inv_le {S : Set G} (hS : Subgroup.closure S = ⊤) (g : G) :
    wordLength S g⁻¹ ≤ wordLength S g := by
  obtain ⟨w, hw, hp, hl⟩ := exists_word hS g
  rw [← hl]
  refine Nat.sInf_le ⟨(w.map fun a ↦ a⁻¹).reverse, fun a ha ↦ ?_, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    rw [inv_inv]
    exact (hw b hb).symm
  · rw [← hp, List.prod_inv_reverse]
  · rw [List.length_reverse, List.length_map]

/-- The word metric is symmetric. -/
theorem wordDist_comm {S : Set G} (hS : Subgroup.closure S = ⊤) (x y : G) :
    wordDist S x y = wordDist S y x := by
  have key : ∀ u v : G, wordDist S u v ≤ wordDist S v u := by
    intro u v
    have h := wordLength_inv_le hS (v⁻¹ * u)
    rwa [mul_inv_rev, inv_inv] at h
  exact le_antisymm (key x y) (key y x)

/-! ## The equivalence relations -/

/-- Every finitely generated group is bilipschitz equivalent to itself. -/
theorem bilipschitzEquivalent_refl [Group.FG G] : BilipschitzEquivalent G G :=
  (SameShape.refl G).bilipschitzEquivalent

/-- Every finitely generated group is quasi-isometric to itself. -/
theorem quasiIsometric_refl [Group.FG G] : QuasiIsometric G G :=
  (bilipschitzEquivalent_refl (G := G)).quasiIsometric

/-- The trivial group is not quasi-isometric to the integers. -/
theorem not_quasiIsometric_int : ¬ QuasiIsometric Unit (Multiplicative ℤ) := by
  rintro ⟨S, T, -, hT, f, A, B, -, -, -, hB⟩
  obtain ⟨C, hC⟩ := (Controlled.of_hom (MonoidHom.id (Multiplicative ℤ))).lipschitz T hT closure_one
  obtain ⟨N, hN⟩ := exists_nat_gt (C * B)
  let c : ℤ := Multiplicative.toAdd (f ())
  obtain ⟨x, hx⟩ := hB (Multiplicative.ofAdd (c + N))
  have h1 : wordDist {one} (f x) (Multiplicative.ofAdd (c + N)) ≤
      C * wordDist (T : Set (Multiplicative ℤ)) (f x) (Multiplicative.ofAdd (c + N)) := hC _ _
  have h2 : wordDist {one} (f x) (Multiplicative.ofAdd (c + N)) = N := by
    have h3 := wordDist_int c (c + N)
    rw [add_sub_cancel_left, Int.natAbs_natCast] at h3
    exact h3
  have h4 : (N : ℝ) ≤ C * wordDist (T : Set (Multiplicative ℤ)) (f x)
      (Multiplicative.ofAdd (c + N)) := by
    exact_mod_cast h2.symm.le.trans h1
  have h5 := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) C)
  linarith

/-- The trivial group is not bilipschitz equivalent to the integers. -/
theorem not_bilipschitzEquivalent_int : ¬ BilipschitzEquivalent Unit (Multiplicative ℤ) :=
  fun h ↦ not_quasiIsometric_int h.quasiIsometric

/-- The group of all sequences of integers is isomorphic to its product with the integers. -/
def sequencesEquiv : (ℕ → Multiplicative ℤ) ≃* (ℕ → Multiplicative ℤ) × Multiplicative ℤ where
  toFun x := (fun i ↦ x (i + 1), x 0)
  invFun y i := match i with
    | 0 => y.2
    | i + 1 => y.1 i
  left_inv x := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-! ## Swallowable groups -/

/-- The integers are not swallowable, since all their commutators are trivial. -/
theorem not_isSwallowable_int : ¬ IsSwallowable (Multiplicative ℤ) := by
  rintro ⟨g, s, h, -, hn⟩
  have e : s * h * s⁻¹ * h⁻¹ = 1 := by
    rw [mul_comm s h, mul_inv_cancel_right, mul_inv_cancel]
  have hle : (⊤ : Subgroup (Multiplicative ℤ)) ≤ ⊥ := by
    rw [← hn]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (Subgroup.mem_bot.2 e))
  have h2 : (1 : ℤ) = 0 :=
    congrArg Multiplicative.toAdd (Subgroup.mem_bot.1 (hle (Subgroup.mem_top one)))
  exact one_ne_zero h2

/-- The group of maps of the line in the proof is swallowable, and it is not trivial. -/
theorem isSwallowable_and_nontrivial : IsSwallowable lineGroup ∧ Nontrivial lineGroup := by
  refine ⟨isSwallowable_lineGroup, ⟨turnK, 1, fun h ↦ ?_⟩⟩
  have h1 : (turnK : ℝ ≃o ℝ) 0 = ((1 : lineGroup) : ℝ ≃o ℝ) 0 :=
    congrArg (fun k : lineGroup ↦ (k : ℝ ≃o ℝ) 0) h
  rw [coe_turnK, Subgroup.coe_one, RelIso.one_apply, Line.turn_apply, zero_add] at h1
  exact one_ne_zero h1

end BridsonQuestion116.ModelTests
