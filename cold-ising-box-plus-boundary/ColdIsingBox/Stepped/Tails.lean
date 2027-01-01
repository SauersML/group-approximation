/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.GlueInterface

/-!
# Fields with straight tails

A field without excess far in time has finitely many finite walls, whatever its ground state.
So two such fields can be glued whenever a junction exists, and the glued field is again such a
field.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b : Cell 2 → Col} {r N₀ : ℕ} {w : Set (Piece 2)}

/-- The bad faces of two straight times in a row have a common vertex. -/
theorem straight_link (h : NearPath s σ a) {t : ℤ} (z₀ : texc s a t = 0)
    (z₁ : texc s a (t + 1) = 0) : ∃ p q v, p ∈ bad a ∧ q ∈ bad a ∧ ptime s p = t ∧
      ptime s q = t + 1 ∧ v ∈ p.verts ∧ v ∈ q.verts := by
  obtain ⟨u, v, uv, hu, hv⟩ := straight_of_texc h z₀
  obtain ⟨v', y, vy, hv', hy⟩ := straight_of_texc h z₁
  obtain rfl : v = v' := hv.unique hv'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ → ℤ, ∀ x, ρ x = if x ≤ t then u + (t - x)
      else if x = t + 1 then v else y + (x - t - 2) := ⟨_, fun _ ↦ rfl⟩
  have r0 : ρ t = u := by
    rw [hρ, if_pos le_rfl, sub_self, add_zero]
  have r1 : ρ (t + 1) = v := by
    rw [hρ, if_neg (by omega), if_pos rfl]
  have r2 : ρ (t + 1 + 1) = y := by
    rw [hρ, if_neg (by omega), if_neg (by omega)]
    omega
  have path : IsPath ρ := by
    intro x
    rw [hρ x, hρ (x + 1)]
    split_ifs <;> omega
  have even : (ρ 0 + s) % 2 = 0 := by
    have := hu.1
    rw [hρ]
    split_ifs <;> omega
  have agree : ∀ x, t ≤ tm s x → tm s x ≤ t + 1 + 1 → a x = diag s ρ x := by
    intro x l r
    change _ = flat (diagH s ρ x)
    unfold diagH
    obtain e | e | e : tm s x = t ∨ tm s x = t + 1 ∨ tm s x = t + 1 + 1 := by omega
    · rw [hu.2 x e, e, r0]
    · rw [hv.2 x e, e, r1]
    · rw [hy.2 x e, e, r2]
  have tg : ∀ x, ptime s (gam s ρ x) = x := by
    intro x
    have := wpt_eq path even x
    unfold gam
    split_ifs <;> simp only [ptime_zero, ptime_one, tm, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> omega
  have bd : ∀ x, t ≤ x → x ≤ t + 1 → gam s ρ x ∈ bad a := by
    intro x l r
    refine (bad_congr (b := diag s ρ) fun c hc ↦ ?_).2 (by
      rw [bad_diag path even]
      exact ⟨x, rfl⟩)
    have := tm_cellsOf (s := s) hc
    rw [tg] at this
    exact agree c (by omega) (by omega)
  exact ⟨gam s ρ t, gam s ρ (t + 1), wpt s ρ (t + 1), bd t le_rfl (by omega),
    bd (t + 1) (by omega) le_rfl, tg t, tg (t + 1), (mem_gam path even t _).2 (Or.inr rfl),
    (mem_gam path even (t + 1) _).2 (Or.inl rfl)⟩

/-- No excess from the time `T` on, in both directions. -/
def Tail (s : ℤ) (a : Cell 2 → Col) : Prop := ∃ T : ℕ, ∀ t : ℤ, (T : ℤ) ≤ |t| → texc s a t = 0

/-- **A field with straight tails has finitely many finite walls.** -/
theorem few_of_tail (h : NearPath s σ a) (ht : Tail s a) : FewWalls a := by
  have P : Facts 2 := facts_of_two_le le_rfl
  obtain ⟨T, hT⟩ := ht
  have unb : ∀ w : Set (Piece 2), w.Finite → ∃ M : ℤ, ∀ p ∈ w, -M ≤ ptime s p ∧ ptime s p ≤ M := by
    intro w fin
    obtain ⟨M, hM⟩ := (fin.image fun p ↦ |ptime s p|).bddAbove
    refine ⟨M, fun p hp ↦ abs_le.1 (hM ⟨p, hp, rfl⟩)⟩
  have meets : ∀ w : Set (Piece 2), IsWall (bad a) w → w.Finite →
      ∃ p ∈ w, -(T : ℤ) ≤ ptime s p ∧ ptime s p ≤ T := by
    intro w hw fin
    obtain ⟨p, hp⟩ := P.nonempty hw
    by_contra none
    obtain ⟨M, hM⟩ := unb w fin
    have mp := hM p hp
    have big : (T : ℤ) < ptime s p ∨ ptime s p < -(T : ℤ) := by
      by_contra c
      exact none ⟨p, hp, by omega, by omega⟩
    rcases big with big | big
    · have up : ∀ n : ℕ, ∃ q ∈ w, ptime s q = ptime s p + n := by
        intro n
        induction n with
        | zero => exact ⟨p, hp, by simp⟩
        | succ n ih =>
          obtain ⟨q, hq, e⟩ := ih
          have z₀ : texc s a (ptime s p + n) = 0 := hT _ (le_trans (by omega) (le_abs_self _))
          have z₁ : texc s a (ptime s p + n + 1) = 0 :=
            hT _ (le_trans (by omega) (le_abs_self _))
          obtain ⟨x, y, v, hx, hy, tx, ty, vx, vy⟩ := straight_link h z₀ z₁
          have ex : x = q := eq_of_texc h z₀ hx (P.subset hw hq) tx e
          refine ⟨y, P.mem_wall hw hy vy ⟨q, hq, ex ▸ vx⟩, ?_⟩
          rw [ty]
          push_cast
          ring
      obtain ⟨q, hq, e⟩ := up (M - ptime s p + 1).toNat
      have := hM q hq
      omega
    · have down : ∀ n : ℕ, ∃ q ∈ w, ptime s q = ptime s p - n := by
        intro n
        induction n with
        | zero => exact ⟨p, hp, by simp⟩
        | succ n ih =>
          obtain ⟨q, hq, e⟩ := ih
          have z₀ : texc s a (ptime s p - n - 1) = 0 := hT _ (le_trans (by omega) (neg_le_abs _))
          have z₁ : texc s a (ptime s p - n - 1 + 1) = 0 :=
            hT _ (le_trans (by omega) (neg_le_abs _))
          obtain ⟨x, y, v, hx, hy, tx, ty, vx, vy⟩ := straight_link h z₀ z₁
          have ey : y = q := eq_of_texc h z₁ hy (P.subset hw hq) ty (by rw [e]; ring)
          refine ⟨x, P.mem_wall hw hx vx ⟨q, hq, ey ▸ vy⟩, ?_⟩
          rw [tx]
          push_cast
          ring
      obtain ⟨q, hq, e⟩ := down (ptime s p + M + 1).toNat
      have := hM q hq
      omega
  have S : (⋃ t ∈ Set.Icc (-(T : ℤ)) T, tpieces s a t).Finite :=
    (Set.finite_Icc _ _).biUnion fun t _ ↦ finite_tpieces h t
  have sub : {w | IsWall (bad a) w ∧ w.Finite} ⊆ (fun p ↦
      {q | Relation.ReflTransGen (Linked (bad a)) p q}) ''
      (⋃ t ∈ Set.Icc (-(T : ℤ)) T, tpieces s a t) := by
    rintro w ⟨hw, fin⟩
    obtain ⟨p, hp, l, u⟩ := meets w hw fin
    exact ⟨p, Set.mem_biUnion (x := ptime s p) ⟨l, u⟩ ⟨P.subset hw hp, rfl⟩,
      (Decompose.eq_class hw hp).symm⟩
  exact (S.image _).subset sub

namespace Junction

variable (h : Junction r N₀ s j σ τ a b)
include h

theorem tail (ta : Tail s a) (tb : Tail s b) : Tail s (glue s j a b) := by
  obtain ⟨A, hA⟩ := ta
  obtain ⟨B, hB⟩ := tb
  refine ⟨A + B + j.natAbs + 1, fun t ht ↦ ?_⟩
  push_cast at ht
  have := abs_cases t
  have := abs_cases j
  rcases lt_or_ge t j with c | c
  · rw [h.texc_lt c]
    exact hA t (by omega)
  · rw [h.texc_ge c]
    exact hB t (by omega)

/-- A junction of two fields with straight tails is a joint. -/
theorem joint (ta : Tail s a) (tb : Tail s b) : Joint r N₀ s j σ τ a b :=
  ⟨h, few_of_tail h.left ta, few_of_tail h.right tb, few_of_tail h.near (h.tail ta tb)⟩

end Junction

end ColdIsing.Stepped
