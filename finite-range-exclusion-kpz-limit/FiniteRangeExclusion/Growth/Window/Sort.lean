/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Paths
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.PiLex

/-!
# One word of rings for two paths

Read two paths with the steps `s` and `t` as one word, whose letter at the place `i` is the pair
`(s i, t i)`.  There are four letters: both steps down, both up, `(-, +)` and `(+, -)`.  Exchanging two
neighbouring letters is a single ring that acts rightly on both paths, unless the two letters are
`(-, +)` and `(+, -)`.

If every letter `(-, +)` stands before every letter `(+, -)`, then down-rings alone sort the word into
the order `(-, -)`, `(-, +)`, `(+, -)`, `(+, +)`, and up-rings undo this (`exists_down`).  So one word of
rings leads from a pair of paths to every rearrangement of the same kind (`reach_of_perm`).  Three
cases are used later: the two paths differ by a flip (`reach_inner`), or in one step, where the second
path goes up (`reach_right`) or down (`reach_left`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

variable {m : ℕ}

/-- One word of rings takes `s` to `s'` and `t` to `t'`. -/
def Reach (s t s' t' : Steps m) : Prop :=
  ∃ w : List (Fin m × Bool), run w s = s' ∧ run w t = t'

theorem Reach.refl (s t : Steps m) : Reach s t s t :=
  ⟨[], rfl, rfl⟩

theorem Reach.trans {s t s' t' s'' t'' : Steps m} (h : Reach s t s' t') (h' : Reach s' t' s'' t'') :
    Reach s t s'' t'' := by
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨w', h3, h4⟩ := h'
  exact ⟨w ++ w', by rw [run_append, h1, h3], by rw [run_append, h2, h4]⟩

/-! ### One exchange -/

theorem flip_eq_self {j : Fin m} {s : Steps m} (h : s j.castSucc = s j.succ) : flip j s = s := by
  funext i
  by_cases h1 : i = j.castSucc
  · rw [h1, flip_left, h]
  · by_cases h2 : i = j.succ
    · rw [h2, flip_right, h]
    · rw [flip_of_ne j s h1 h2]

theorem steps_eq {j : Fin m} {s : Steps m} (h : s j.succ = true → s j.castSucc = true)
    (h1 : ¬ (s j.castSucc = true ∧ s j.succ = false)) : s j.castSucc = s j.succ := by
  rcases inc_cases (s j.castSucc) with ⟨a, _⟩ | ⟨a, _⟩ <;>
    rcases inc_cases (s j.succ) with ⟨b, _⟩ | ⟨b, _⟩
  · rw [a, b]
  · exact absurd ⟨a, b⟩ h1
  · rw [h b, b]
  · rw [a, b]

theorem fall_eq_flip {j : Fin m} {s : Steps m} (h : s j.succ = true → s j.castSucc = true) :
    fall j s = flip j s := by
  by_cases h1 : s j.castSucc = true ∧ s j.succ = false
  · exact if_pos h1
  · have e : fall j s = s := if_neg h1
    rw [e, flip_eq_self (steps_eq h h1)]

theorem rise_flip {j : Fin m} {s : Steps m} (h : s j.succ = true → s j.castSucc = true) :
    rise j (flip j s) = s := by
  by_cases h1 : s j.castSucc = true ∧ s j.succ = false
  · have h2 : flip j s j.castSucc = false ∧ flip j s j.succ = true :=
      ⟨(flip_left j s).trans h1.2, (flip_right j s).trans h1.1⟩
    have e : rise j (flip j s) = flip j (flip j s) := if_pos h2
    rw [e, flip_flip]
  · rcases rise_eq_or j (flip j s) with e | e
    · rw [e, flip_eq_self (steps_eq h h1)]
    · rw [e, flip_flip]

/-- If neither path has a minimum at `j`, one down-ring exchanges the two steps in both paths, and one
up-ring undoes this. -/
theorem reach_flip {j : Fin m} {s t : Steps m} (hs : s j.succ = true → s j.castSucc = true)
    (ht : t j.succ = true → t j.castSucc = true) :
    Reach s t (flip j s) (flip j t) ∧ Reach (flip j s) (flip j t) s t := by
  constructor
  · refine ⟨[(j, false)], ?_, ?_⟩
    · rw [run_cons, run_nil, hit_false, fall_eq_flip hs]
    · rw [run_cons, run_nil, hit_false, fall_eq_flip ht]
  · refine ⟨[(j, true)], ?_, ?_⟩
    · rw [run_cons, run_nil, hit_true, rise_flip hs]
    · rw [run_cons, run_nil, hit_true, rise_flip ht]

/-! ### Sorting by exchanges of neighbours -/

theorem castSucc_lt (j : Fin m) : j.castSucc < j.succ :=
  Fin.lt_def.2 (Nat.lt_add_one (j : ℕ))

/-- A property of permutations that survives the exchange of a neighbouring descent holds for a
permutation that sorts `f`. -/
theorem exists_sorted (f : Fin (m + 1) → ℕ) (P : Equiv.Perm (Fin (m + 1)) → Prop) (h1 : P 1)
    (h : ∀ (σ : Equiv.Perm (Fin (m + 1))) (j : Fin m), P σ → f (σ j.succ) < f (σ j.castSucc) →
      P (σ * Equiv.swap j.castSucc j.succ)) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), P σ ∧ Monotone (f ∘ σ) := by
  classical
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image (univ.filter P)
    (fun σ : Equiv.Perm (Fin (m + 1)) ↦ toLex (f ∘ σ)) ⟨1, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  refine ⟨σ, (mem_filter.1 hσ).2, Fin.monotone_iff_le_succ.2 fun j ↦ ?_⟩
  by_contra hj
  have h2 : f (σ j.succ) < f (σ j.castSucc) := not_le.1 hj
  have h3 := h σ j (mem_filter.1 hσ).2 h2
  have h4 : toLex (f ∘ σ) ≤ toLex ((f ∘ σ) ∘ Equiv.swap j.castSucc j.succ) :=
    hmin _ (mem_filter.2 ⟨mem_univ _, h3⟩)
  have h5 : toLex ((f ∘ σ) ∘ Equiv.swap j.castSucc j.succ) < toLex (f ∘ σ) :=
    Pi.lex_desc (castSucc_lt j).le h2
  exact absurd h4 (not_le.2 h5)

/-- What an exchange of neighbours does to places. -/
theorem swap_val (j : Fin m) (x : Fin (m + 1)) :
    ((x : ℕ) = j ∧ ((Equiv.swap j.castSucc j.succ x : Fin (m + 1)) : ℕ) = (j : ℕ) + 1) ∨
      ((x : ℕ) = (j : ℕ) + 1 ∧ ((Equiv.swap j.castSucc j.succ x : Fin (m + 1)) : ℕ) = j) ∨
      ((x : ℕ) ≠ j ∧ (x : ℕ) ≠ (j : ℕ) + 1 ∧
        ((Equiv.swap j.castSucc j.succ x : Fin (m + 1)) : ℕ) = x) := by
  by_cases h1 : x = j.castSucc
  · have e : Equiv.swap j.castSucc j.succ x = j.succ := by rw [h1, Equiv.swap_apply_left]
    exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val e⟩
  · by_cases h2 : x = j.succ
    · have e : Equiv.swap j.castSucc j.succ x = j.castSucc := by rw [h2, Equiv.swap_apply_right]
      exact Or.inr (Or.inl ⟨congrArg Fin.val h2, congrArg Fin.val e⟩)
    · exact Or.inr (Or.inr ⟨fun e ↦ h1 (Fin.ext e), fun e ↦ h2 (Fin.ext e),
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h1 h2)⟩)

/-- An exchange of neighbours changes the order of no other pair. -/
theorem lt_of_swap_lt {j : Fin m} {x y : Fin (m + 1)}
    (h : Equiv.swap j.castSucc j.succ x < Equiv.swap j.castSucc j.succ y)
    (hne : ¬ (Equiv.swap j.castSucc j.succ x = j.castSucc ∧
      Equiv.swap j.castSucc j.succ y = j.succ)) : x < y := by
  have h1 := Fin.lt_def.1 h
  have h2 : ¬ (((Equiv.swap j.castSucc j.succ x : Fin (m + 1)) : ℕ) = j ∧
      ((Equiv.swap j.castSucc j.succ y : Fin (m + 1)) : ℕ) = (j : ℕ) + 1) :=
    fun e ↦ hne ⟨Fin.ext e.1, Fin.ext e.2⟩
  refine Fin.lt_def.2 ?_
  rcases swap_val j x with a | a | a <;> rcases swap_val j y with b | b | b <;> omega

/-! ### Words in four letters -/

/-- The letter at the place `i`, as a number: `(-, -)`, `(-, +)`, `(+, -)`, `(+, +)` are `0, 1, 2, 3`. -/
def letter (s t : Steps m) (i : Fin (m + 1)) : ℕ :=
  2 * (s i).toNat + (t i).toNat

theorem letter_inj : ∀ a b a' b' : Bool, 2 * a.toNat + b.toNat = 2 * a'.toNat + b'.toNat →
    a = a' ∧ b = b' := by
  decide

theorem letter_descent : ∀ a b a' b' : Bool, 2 * a'.toNat + b'.toNat < 2 * a.toNat + b.toNat →
    ¬ (a = true ∧ b = false ∧ a' = false ∧ b' = true) →
      (a' = true → a = true) ∧ (b' = true → b = true) := by
  decide

theorem letter_no_descent : ∀ a b a' b' : Bool, 2 * a'.toNat + b'.toNat < 2 * a.toNat + b.toNat →
    ¬ (a = false ∧ b = true ∧ a' = true ∧ b' = false) := by
  decide

/-- Every letter `(-, +)` stands before every letter `(+, -)`. -/
def StarFirst (s t : Steps m) : Prop :=
  ∀ p q, s p = false → t p = true → s q = true → t q = false → p < q

/-- Down-rings sort the word, and up-rings undo this. -/
theorem exists_down {s t : Steps m} (h : StarFirst s t) : ∃ σ : Equiv.Perm (Fin (m + 1)),
    (Reach s t (s ∘ σ) (t ∘ σ) ∧ Reach (s ∘ σ) (t ∘ σ) s t) ∧ Monotone (letter s t ∘ σ) := by
  have key : ∀ (σ : Equiv.Perm (Fin (m + 1))) (j : Fin m),
      ((Reach s t (s ∘ σ) (t ∘ σ) ∧ Reach (s ∘ σ) (t ∘ σ) s t) ∧ StarFirst (s ∘ σ) (t ∘ σ)) →
      letter s t (σ j.succ) < letter s t (σ j.castSucc) →
      ((Reach s t (s ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (m + 1))))
          (t ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (m + 1)))) ∧
        Reach (s ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (m + 1))))
          (t ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (m + 1)))) s t) ∧
        StarFirst (s ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (m + 1))))
          (t ∘ (σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (m + 1))))) := by
    rintro σ j ⟨⟨r1, r2⟩, hf⟩ hlt
    have hno : ¬ (s (σ j.castSucc) = true ∧ t (σ j.castSucc) = false ∧ s (σ j.succ) = false ∧
        t (σ j.succ) = true) := by
      rintro ⟨e1, e2, e3, e4⟩
      exact lt_asymm (castSucc_lt j) (hf j.succ j.castSucc e3 e4 e1 e2)
    have hd := letter_descent (s (σ j.castSucc)) (t (σ j.castSucc)) (s (σ j.succ)) (t (σ j.succ))
      hlt hno
    obtain ⟨q1, q2⟩ := reach_flip (j := j) (s := s ∘ σ) (t := t ∘ σ) hd.1 hd.2
    refine ⟨⟨r1.trans q1, Reach.trans q2 r2⟩, ?_⟩
    intro p q h1 h2 h3 h4
    refine lt_of_swap_lt (j := j) (hf (Equiv.swap j.castSucc j.succ p)
      (Equiv.swap j.castSucc j.succ q) h1 h2 h3 h4) fun e ↦ ?_
    have a1 : s (σ (Equiv.swap j.castSucc j.succ p)) = false := h1
    have a2 : t (σ (Equiv.swap j.castSucc j.succ p)) = true := h2
    have a3 : s (σ (Equiv.swap j.castSucc j.succ q)) = true := h3
    have a4 : t (σ (Equiv.swap j.castSucc j.succ q)) = false := h4
    rw [e.1] at a1 a2
    rw [e.2] at a3 a4
    exact letter_no_descent (s (σ j.castSucc)) (t (σ j.castSucc)) (s (σ j.succ)) (t (σ j.succ))
      hlt ⟨a1, a2, a3, a4⟩
  obtain ⟨σ, hσ, hm⟩ := exists_sorted (letter s t)
    (fun σ ↦ (Reach s t (s ∘ σ) (t ∘ σ) ∧ Reach (s ∘ σ) (t ∘ σ) s t) ∧ StarFirst (s ∘ σ) (t ∘ σ))
    ⟨⟨Reach.refl s t, Reach.refl s t⟩, h⟩ key
  exact ⟨σ, hσ.1, hm⟩

/-- One word of rings leads from a pair of paths to each rearrangement of the pair. -/
theorem reach_of_perm {s t : Steps m} (π : Equiv.Perm (Fin (m + 1))) (h : StarFirst s t)
    (h' : StarFirst (s ∘ π) (t ∘ π)) : Reach s t (s ∘ π) (t ∘ π) := by
  obtain ⟨σ, hσ, hm⟩ := exists_down h
  obtain ⟨τ, hτ, hm'⟩ := exists_down h'
  have hm'' : Monotone (letter s t ∘ (π * τ : Equiv.Perm (Fin (m + 1)))) := hm'
  have e := Tuple.unique_monotone hm hm''
  have e1 : s ∘ σ = (s ∘ π) ∘ τ := by
    funext i
    exact (letter_inj (s (σ i)) (t (σ i)) (s (π (τ i))) (t (π (τ i))) (congrFun e i)).1
  have e2 : t ∘ σ = (t ∘ π) ∘ τ := by
    funext i
    exact (letter_inj (s (σ i)) (t (σ i)) (s (π (τ i))) (t (π (τ i))) (congrFun e i)).2
  have h2 := hτ.2
  rw [← e1, ← e2] at h2
  exact hσ.1.trans h2

/-! ### Rearrangements of a path -/

theorem height_last (s : Steps m) :
    height s (m + 1) = 2 * (#{i : Fin (m + 1) | s i = true} : ℤ) - (m + 1) := by
  have h : ∀ i : Fin (m + 1), (if (i : ℕ) < m + 1 then inc (s i) else 0) =
      2 * (if s i = true then (1 : ℤ) else 0) - 1 := by
    intro i
    rw [if_pos i.isLt]
    rcases inc_cases (s i) with ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos a]
      omega
    · have a' : ¬ s i = true := by
        rw [a]
        decide
      rw [if_neg a']
      omega
  rw [height_eq, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- Two paths with the same ends have the same steps in another order. -/
theorem exists_perm {s w : Steps m} (h : SameEnds s w) :
    ∃ π : Equiv.Perm (Fin (m + 1)), ∀ i, s (π i) = w i := by
  have h0 : height s (m + 1) = height w (m + 1) := h
  have hc : #{i : Fin (m + 1) | w i = true} = #{i : Fin (m + 1) | s i = true} := by
    rw [height_last, height_last] at h0
    omega
  have hc' : Fintype.card {i // w i = true} = Fintype.card {i // s i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hc]
  obtain ⟨e⟩ : Nonempty ({i // w i = true} ≃ {i // s i = true}) := ⟨Fintype.equivOfCardEq hc'⟩
  refine ⟨e.extendSubtype, fun i ↦ ?_⟩
  by_cases hi : w i = true
  · rw [hi]
    exact e.extendSubtype_mem i hi
  · have h1 := e.extendSubtype_not_mem i hi
    exact (Bool.eq_false_of_not_eq_true h1).trans (Bool.eq_false_of_not_eq_true hi).symm

/-- The rearrangement can be chosen such that it takes the place `p'` to the place `p`. -/
theorem adjust {s w : Steps m} {π : Equiv.Perm (Fin (m + 1))} (h : ∀ i, s (π i) = w i)
    {p p' : Fin (m + 1)} (hp : s p = w p') : ∃ π' : Equiv.Perm (Fin (m + 1)),
      (∀ i, s (π' i) = w i) ∧ π' p' = p ∧ ∀ i, i ≠ p' → π i ≠ p → π' i = π i := by
  refine ⟨Equiv.swap p (π p') * π, fun i ↦ ?_, ?_, fun i h1 h2 ↦ ?_⟩
  · rw [Equiv.Perm.mul_apply]
    by_cases h1 : π i = p
    · rw [h1, Equiv.swap_apply_left, h, ← hp, ← h1, h]
    · by_cases h2 : i = p'
      · rw [h2, Equiv.swap_apply_right, hp]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 fun e ↦ h2 (π.injective e), h]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 fun e ↦ h1 (π.injective e)]

/-! ### The three cases -/

theorem starFirst_flip {j : Fin m} {s : Steps m} (hs : s j.castSucc = false ∧ s j.succ = true) :
    StarFirst s (flip j s) := by
  intro p q h1 h2 h3 h4
  have hp : p = j.castSucc := by
    by_contra h5
    by_cases h6 : p = j.succ
    · rw [h6, hs.2] at h1
      exact absurd h1 (by decide)
    · rw [flip_of_ne j s h5 h6, h1] at h2
      exact absurd h2 (by decide)
  have hq : q = j.succ := by
    by_contra h5
    by_cases h6 : q = j.castSucc
    · rw [h6, hs.1] at h3
      exact absurd h3 (by decide)
    · rw [flip_of_ne j s h6 h5, h3] at h4
      exact absurd h4 (by decide)
  rw [hp, hq]
  exact castSucc_lt j

/-- **Connection.**  One word of rings takes a flip to any other flip in the same class, for the lower
and the higher path at once. -/
theorem reach_inner {s w : Steps m} {i j : Fin m} (h : SameEnds s w)
    (hs : s i.castSucc = false ∧ s i.succ = true) (hw : w j.castSucc = false ∧ w j.succ = true) :
    Reach s (flip i s) w (flip j w) := by
  obtain ⟨π₀, h0⟩ := exists_perm h
  obtain ⟨π₁, h1, h2, -⟩ := adjust h0 (hs.1.trans hw.1.symm)
  obtain ⟨π, h3, h4, h5⟩ := adjust h1 (hs.2.trans hw.2.symm)
  have h6 : π j.castSucc = i.castSucc := by
    rw [h5 j.castSucc (castSucc_lt j).ne (by rw [h2]; exact (castSucc_lt i).ne), h2]
  have e1 : s ∘ π = w := funext h3
  have e2 : flip i s ∘ π = flip j w := by
    funext x
    rw [Function.comp_apply]
    by_cases h7 : x = j.castSucc
    · rw [h7, h6, flip_left, flip_left, hs.2, hw.2]
    · by_cases h8 : x = j.succ
      · rw [h8, h4, flip_right, flip_right, hs.1, hw.1]
      · rw [flip_of_ne j w h7 h8, ← h3 x]
        refine flip_of_ne i s (fun e ↦ h7 (π.injective ?_)) (fun e ↦ h8 (π.injective ?_))
        · rw [e, h6]
        · rw [e, h4]
  have h9 := reach_of_perm π (starFirst_flip hs) (by rw [e1, e2]; exact starFirst_flip hw)
  rwa [e1, e2] at h9

theorem update_comp {s w : Steps m} {π : Equiv.Perm (Fin (m + 1))} (h : ∀ i, s (π i) = w i)
    {p p' : Fin (m + 1)} (hp : π p' = p) (v : Bool) :
    Function.update s p v ∘ π = Function.update w p' v := by
  funext x
  rw [Function.comp_apply]
  by_cases h1 : x = p'
  · rw [h1, hp, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h1, ← h x]
    refine Function.update_of_ne (fun e ↦ h1 (π.injective ?_)) _ _
    rw [e, hp]

theorem starFirst_up (s : Steps m) (p : Fin (m + 1)) : StarFirst s (Function.update s p true) := by
  intro x y _ _ h3 h4
  exfalso
  by_cases h : y = p
  · rw [h, Function.update_self] at h4
    exact absurd h4 (by decide)
  · rw [Function.update_of_ne h, h3] at h4
    exact absurd h4 (by decide)

theorem starFirst_down (s : Steps m) (p : Fin (m + 1)) :
    StarFirst s (Function.update s p false) := by
  intro x y h1 h2 _ _
  exfalso
  by_cases h : x = p
  · rw [h, Function.update_self] at h2
    exact absurd h2 (by decide)
  · rw [Function.update_of_ne h, h1] at h2
    exact absurd h2 (by decide)

/-- The second path has one more step up: this place can be brought anywhere. -/
theorem reach_right {s w : Steps m} {p p' : Fin (m + 1)} (h : SameEnds s w) (hp : s p = false)
    (hw : w p' = false) : Reach s (Function.update s p true) w (Function.update w p' true) := by
  obtain ⟨π₀, h0⟩ := exists_perm h
  obtain ⟨π, h1, h2, -⟩ := adjust h0 (hp.trans hw.symm)
  have e1 : s ∘ π = w := funext h1
  have e2 := update_comp h1 h2 true
  have h3 := reach_of_perm π (starFirst_up s p) (by rw [e1, e2]; exact starFirst_up w p')
  rwa [e1, e2] at h3

/-- The second path has one more step down: this place can be brought anywhere. -/
theorem reach_left {s w : Steps m} {p p' : Fin (m + 1)} (h : SameEnds s w) (hp : s p = true)
    (hw : w p' = true) : Reach s (Function.update s p false) w (Function.update w p' false) := by
  obtain ⟨π₀, h0⟩ := exists_perm h
  obtain ⟨π, h1, h2, -⟩ := adjust h0 (hp.trans hw.symm)
  have e1 : s ∘ π = w := funext h1
  have e2 := update_comp h1 h2 false
  have h3 := reach_of_perm π (starFirst_down s p) (by rw [e1, e2]; exact starFirst_down w p')
  rwa [e1, e2] at h3

end FiniteRangeExclusion.Growth.Window
