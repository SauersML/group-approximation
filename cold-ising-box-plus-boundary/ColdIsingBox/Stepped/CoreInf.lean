/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Walls.Count
public import ColdIsingBox.Ising.Walls.Interfaces

/-!
# The core of a connected wall is connected, also if the wall is infinite

For a finite wall this is `Walls.core_connected`.  In the plane every closed function on the faces
is the difference of a function on the cells, and this replaces the finite part of a wall.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Finset

/-- A function on the integers has a primitive. -/
theorem exists_primitive {A : Type} [AddCommGroup A] (f : ℤ → A) :
    ∃ F : ℤ → A, F 0 = 0 ∧ ∀ n, F (n + 1) - F n = f n := by
  refine ⟨fun n ↦ if 0 ≤ n then ∑ k ∈ range n.toNat, f k
    else -∑ k ∈ range (-n).toNat, f (-(k + 1 : ℤ)), by simp, fun n ↦ ?_⟩
  rcases lt_or_ge n 0 with h | h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m + 1 : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have e1 : (-n).toNat = m + 1 := by omega
    rcases Nat.eq_zero_or_pos m with m0 | m0
    · subst m0
      have n1 : n = -1 := by omega
      subst n1
      simp
    · have a : ¬0 ≤ n + 1 := by omega
      have b : ¬0 ≤ n := by omega
      have e2 : (-(n + 1)).toNat = m := by omega
      simp only [if_neg a, if_neg b, e1, e2, sum_range_succ]
      rw [hm]
      abel
  · have a : 0 ≤ n + 1 := by omega
    have e : (n + 1).toNat = n.toNat + 1 := by omega
    have e' : ((n.toNat : ℕ) : ℤ) = n := by omega
    simp only [if_pos a, if_pos h, e, sum_range_succ, e']
    abel

/-- **A closed function on the faces of the plane is a difference.** -/
theorem exists_potential {A : Type} [AddCommGroup A] (δ : Cell 2 → Fin 2 → A)
    (h : Closed δ) : ∃ g : Cell 2 → A, diff g = δ := by
  obtain ⟨F, -, hF⟩ := exists_primitive fun m ↦ δ ![m, 0] 0
  have col := fun m : ℤ ↦ exists_primitive fun n ↦ δ ![m, n] 1
  choose G G0 hG using col
  have d0 : ∀ m n : ℤ, (![m, n] : Cell 2) + dir 0 = ![m + 1, n] := by
    intro m n
    funext j
    fin_cases j <;> simp [dir]
  have d1 : ∀ m n : ℤ, (![m, n] : Cell 2) + dir 1 = ![m, n + 1] := by
    intro m n
    funext j
    fin_cases j <;> simp [dir]
  have eta : ∀ x : Cell 2, x = ![x 0, x 1] := by
    intro x
    funext j
    fin_cases j <;> rfl
  have horiz : ∀ m n : ℤ, (F (m + 1) + G (m + 1) n) - (F m + G m n) - δ ![m, n] 0 = 0 := by
    intro m
    have step : ∀ n : ℤ,
        (F (m + 1) + G (m + 1) (n + 1)) - (F m + G m (n + 1)) - δ ![m, n + 1] 0 =
          (F (m + 1) + G (m + 1) n) - (F m + G m n) - δ ![m, n] 0 := by
      intro n
      have c := h ![m, n] 0 1
      rw [d0, d1] at c
      have u : G (m + 1) (n + 1) = G (m + 1) n + δ ![m + 1, n] 1 := by
        rw [← hG (m + 1) n]
        abel
      have v : G m (n + 1) = G m n + δ ![m, n] 1 := by
        rw [← hG m n]
        abel
      have w : δ ![m, n + 1] 0 = δ ![m, n] 0 + δ ![m + 1, n] 1 - δ ![m, n] 1 := by
        rw [c]
        abel
      rw [u, v, w]
      abel
    have base : (F (m + 1) + G (m + 1) 0) - (F m + G m 0) - δ ![m, 0] 0 = 0 := by
      rw [G0, G0, add_zero, add_zero, hF, sub_self]
    intro n
    induction n using Int.induction_on with
    | zero => exact base
    | succ k ih => rw [step]; exact ih
    | pred k ih =>
      have := step (-(k : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [← this]
      exact ih
  refine ⟨fun x ↦ F (x 0) + G (x 0) (x 1), ?_⟩
  funext x i
  obtain ⟨m, n, e⟩ : ∃ m n : ℤ, x = ![m, n] := ⟨_, _, eta x⟩
  subst e
  unfold diff
  fin_cases i
  · change (F ((![m, n] + dir 0 : Cell 2) 0) + G ((![m, n] + dir 0 : Cell 2) 0)
      ((![m, n] + dir 0 : Cell 2) 1)) - (F m + G m n) = δ ![m, n] 0
    rw [d0]
    exact sub_eq_zero.1 (horiz m n)
  · change (F ((![m, n] + dir 1 : Cell 2) 0) + G ((![m, n] + dir 1 : Cell 2) 0)
      ((![m, n] + dir 1 : Cell 2) 1)) - (F m + G m n) = δ ![m, n] 1
    rw [d1]
    change (F m + G m (n + 1)) - (F m + G m n) = δ ![m, n] 1
    rw [add_sub_add_left_eq_sub]
    exact hG m n

/-- **The core of a connected wall has only one colour**, whether the wall is finite or not. -/
theorem core_connected' {b : Cell 2 → Col} (hw : IsWall (bad b) (bad b))
    (hcol : ∀ x, IsColumn (b x)) (hb : IsInterface b) {χ : Plaq 2 → ZMod 2}
    (hχ : ∀ p ∈ core b, ∀ q ∈ core b, Adjacent p q → χ p = χ q) :
    ∀ p ∈ core b, ∀ q ∈ core b, χ p = χ q := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨τ, hτ⟩ := exists_choice hcol
  obtain ⟨c, hc⟩ : ∃ c : Cell 2 → ZMod 2, ∀ x, c x = χ (.hor x (τ (b x))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (Piece 2),
      S = bad b ∪ {p | ∃ x i, p = .face x i ∧ c x ≠ c (x + dir i)} := ⟨_, rfl⟩
  have hcS : ∀ x i, Piece.face x i ∉ S → c x = c (x + dir i) := by
    intro x i hx
    by_contra h'
    refine hx ?_
    rw [hS]
    exact Or.inr ⟨x, i, rfl, h'⟩
  have hsub : bad b ⊆ S := by
    rw [hS]
    exact Set.subset_union_left
  have hwS : IsWall S (bad b) := by
    refine extend_wall hw hsub fun p hp v hv hvw ↦ ?_
    rw [hS] at hp
    rcases hp with hp | ⟨x, i, rfl, hne⟩
    · exact hp
    · by_contra hx
      have h₁ : x ∈ near (bad b) := ⟨v, hvw, (P.mem_face.1 hv).1⟩
      have h₂ : x + dir i ∈ near (bad b) := ⟨v, hvw, (P.mem_face.1 hv).2⟩
      have e : τ (b (x + dir i)) = τ (b x) := by rw [eq_of_notMem hx]
      refine hne ?_
      rw [hc, hc]
      exact hχ _ ⟨hτ x, h₁⟩ _ ⟨hτ (x + dir i), h₂⟩ (Or.inl ⟨x, i, τ (b x), Or.inl rfl,
        Or.inr (Or.inl (congrArg (Plaq.hor (x + dir i)) e))⟩)
  have dc : ∀ x i, Piece.face x i ∉ S → diff c x i = 0 := by
    intro x i hx
    unfold diff
    rw [hcS x i hx, sub_self]
  obtain ⟨g, hg⟩ := exists_potential _ (P.closed_cut hwS (P.closed_diff c) dc)
  have gin : ∀ x i, Piece.face x i ∈ bad b → g (x + dir i) - g x = c (x + dir i) - c x := by
    intro x i hx
    have e : diff g x i = cut (bad b) (diff c) x i := by rw [hg]
    unfold cut at e
    rw [if_pos hx] at e
    exact e
  have gout : ∀ x i, Piece.face x i ∉ bad b → g x = g (x + dir i) := by
    intro x i hx
    have e : diff g x i = cut (bad b) (diff c) x i := by rw [hg]
    unfold cut at e
    rw [if_neg hx] at e
    exact (sub_eq_zero.1 e).symm
  have flat : ∀ x ∈ near (bad b), ∀ y ∈ near (bad b), c x - g x = c y - g y := by
    refine P.const_near (f := fun x ↦ c x - g x) hwS fun x i v hv hvw ↦ ?_
    by_cases m : Piece.face x i ∈ bad b
    · have e := gin x i m
      rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub (c (x + dir i)), ← e, neg_sub]
    · have n : Piece.face x i ∉ S := fun q ↦ m (P.mem_wall hwS q hv hvw)
      rw [hcS x i n, gout x i m]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ x ∈ near (bad b), c x - g x = s₀ := by
    by_cases hne : (near (bad b)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      exact ⟨c y - g y, fun x hx ↦ flat x hx y hy⟩
    · exact ⟨0, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
  have hself : Fits b b 0 :=
    ⟨fun x _ ↦ funext fun z ↦ congrArg (b x) (sub_zero z).symm, fun _ hp _ _ _ ↦ hp⟩
  obtain ⟨s, -, hs⟩ := hself.colour P hb
    (fun p hp hp' q hq hq' had ↦ hχ p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ had)
    (γ := fun x ↦ s₀ + g x) (fun x i hx ↦ congrArg (fun y ↦ s₀ + y) (gout x i hx))
    (fun x hx z hz hr ↦ by
      have h₁ := (congrArg (fun y ↦ χ (.hor x y)) (eq_choice hτ hz hr)).trans (hc x).symm
      exact h₁.trans (sub_eq_iff_eq_add.1 (hs₀ x hx)))
  exact fun p hp q hq ↦ (hs p hp.1 hp.2).trans (hs q hq.1 hq.2).symm

end ColdIsing.Stepped
