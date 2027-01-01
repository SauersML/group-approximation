/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Window

/-!
# Moves back and forth between two states

* `hasSum_edge`: if `φ` exchanges the states in pairs and the flow in both directions is the same, then
  `∑ F * (G ∘ φ - G)` is minus half of the sum of the products of the differences of `F` and `G`.
* `hasSum_flip`: this for a single flip of a front in a box.
* `two_moves_nonpos`: for the two moves at an end of the box the sum is not positive on increasing
  functions.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open FiniteRangeExclusion.Growth.Front

namespace FiniteRangeExclusion.Growth.Sign

section Pairs

variable {X : Type*} {ν ρ : X → ℝ} {φ : X → X}

/-- **Summation by parts over the pairs `h`, `φ h`.** -/
theorem hasSum_edge (hφ : Function.Involutive φ) (hb : ∀ h, ν (φ h) * ρ (φ h) = ν h * ρ h)
    {F G : X → ℝ} (hF : Bdd F) (hG : Summable fun h => ν h * (ρ h * (G (φ h) - G h))) :
    HasSum (fun h => ν h * (ρ h * ((F (φ h) - F h) * (G (φ h) - G h))))
      (-(2 * ∑' h, ν h * (F h * (ρ h * (G (φ h) - G h))))) := by
  have h1 := (summable_bdd_mul hF hG).hasSum
  have h2 : HasSum (fun h => ν (φ h) * (F (φ h) * (ρ (φ h) * (G (φ (φ h)) - G (φ h)))))
      (∑' h, ν h * (F h * (ρ h * (G (φ h) - G h)))) :=
    (Function.Involutive.toPerm φ hφ).hasSum_iff.2 h1
  have h3 := (h1.add h2).neg
  have e : (fun h => ν h * (ρ h * ((F (φ h) - F h) * (G (φ h) - G h)))) =
      fun h => -(ν h * (F h * (ρ h * (G (φ h) - G h))) +
        ν (φ h) * (F (φ h) * (ρ (φ h) * (G (φ (φ h)) - G (φ h))))) := by
    funext h
    rw [hφ h]
    linear_combination (-(F (φ h) * (G (φ h) - G h))) * hb h
  rw [e, two_mul]
  exact h3

/-- The sum converges for functions near `a`, if it does for `a`. -/
theorem summable_edge (hφ : Function.Involutive φ) (hb : ∀ h, ν (φ h) * ρ (φ h) = ν h * ρ h)
    (hρ : Bdd ρ) {a G : X → ℝ} (ha : Summable fun h => ν h * (ρ h * (a (φ h) - a h)))
    (hG : Summable fun h => ν h * (G h - a h)) :
    Summable fun h => ν h * (ρ h * (G (φ h) - G h)) := by
  have h1 := summable_bdd_mul hρ hG
  have h2 : Summable fun h => ν (φ h) * (ρ (φ h) * (G (φ h) - a (φ h))) :=
    (Function.Involutive.toPerm φ hφ).summable_iff.2 h1
  refine ((h2.sub h1).add ha).congr fun h => ?_
  linear_combination (G (φ h) - a (φ h)) * hb h

/-- Two moves `u` and `d` that undo each other: in the states with the property `S` only `u` moves, in the
others only `d`.  On increasing functions the sum of `F * (generator of G)` is not positive.  The function
`G` is near `a`, and `a` does not change under the two moves. -/
theorem two_moves_nonpos [Preorder X] {T S : X → Prop} {u d : X → X} {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hν : ∀ h, 0 ≤ ν h) (h0 : ∀ h, ¬ T h → ν h = 0)
    (hS : ∀ h, T h → S h → d h = h ∧ h ≤ u h ∧ T (u h) ∧ ¬ S (u h) ∧ d (u h) = h ∧
      ν (u h) * B = ν h * A)
    (hS' : ∀ h, T h → ¬ S h → u h = h ∧ d h ≤ h ∧ T (d h) ∧ S (d h) ∧ u (d h) = h ∧
      ν (d h) * A = ν h * B)
    {F G a : X → ℝ} (hF : Bdd F) (mF : Monotone F) (mG : Monotone G) (hu : ∀ h, a (u h) = a h)
    (hd : ∀ h, a (d h) = a h) (hG : Summable fun h => ν h * (G h - a h)) :
    (Summable fun h => ν h * (A * (G (u h) - G h) + B * (G (d h) - G h))) ∧
      ∑' h, ν h * (F h * (A * (G (u h) - G h) + B * (G (d h) - G h))) ≤ 0 := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : X → X, ∀ h, φ h = if T h then (if S h then u h else d h) else h :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X → ℝ, ∀ h, ρ h = if S h then A else B := ⟨_, fun _ => rfl⟩
  have c1 : ∀ h, T h → S h → φ h = u h ∧ ρ h = A := fun h h1 h2 =>
    ⟨by rw [hφ, if_pos h1, if_pos h2], by rw [hρ, if_pos h2]⟩
  have c2 : ∀ h, T h → ¬ S h → φ h = d h ∧ ρ h = B := fun h h1 h2 =>
    ⟨by rw [hφ, if_pos h1, if_neg h2], by rw [hρ, if_neg h2]⟩
  have c3 : ∀ h, ¬ T h → φ h = h := fun h h1 => by rw [hφ, if_neg h1]
  have hinv : Function.Involutive φ := by
    intro h
    by_cases h1 : T h
    · by_cases h2 : S h
      · obtain ⟨-, -, k3, k4, k5, -⟩ := hS h h1 h2
        rw [(c1 h h1 h2).1, (c2 _ k3 k4).1, k5]
      · obtain ⟨-, -, k3, k4, k5, -⟩ := hS' h h1 h2
        rw [(c2 h h1 h2).1, (c1 _ k3 k4).1, k5]
    · rw [c3 h h1, c3 h h1]
  have hb : ∀ h, ν (φ h) * ρ (φ h) = ν h * ρ h := by
    intro h
    by_cases h1 : T h
    · by_cases h2 : S h
      · obtain ⟨-, -, k3, k4, -, k6⟩ := hS h h1 h2
        rw [(c1 h h1 h2).1, (c2 _ k3 k4).2, (c1 h h1 h2).2, k6]
      · obtain ⟨-, -, k3, k4, -, k6⟩ := hS' h h1 h2
        rw [(c2 h h1 h2).1, (c1 _ k3 k4).2, (c2 h h1 h2).2, k6]
    · rw [c3 h h1]
  -- in every state only one of the two moves counts
  have hone : ∀ h, T h →
      A * (G (u h) - G h) + B * (G (d h) - G h) = ρ h * (G (φ h) - G h) := by
    intro h h1
    by_cases h2 : S h
    · rw [(c1 h h1 h2).1, (c1 h h1 h2).2, (hS h h1 h2).1]
      ring
    · rw [(c2 h h1 h2).1, (c2 h h1 h2).2, (hS' h h1 h2).1]
      ring
  have e1 : ∀ h, ν h * (A * (G (u h) - G h) + B * (G (d h) - G h)) =
      ν h * (ρ h * (G (φ h) - G h)) := by
    intro h
    by_cases h1 : T h
    · rw [hone h h1]
    · rw [h0 h h1, zero_mul, zero_mul]
  have e2 : ∀ h, ν h * (F h * (A * (G (u h) - G h) + B * (G (d h) - G h))) =
      ν h * (F h * (ρ h * (G (φ h) - G h))) := by
    intro h
    by_cases h1 : T h
    · rw [hone h h1]
    · rw [h0 h h1, zero_mul, zero_mul]
  have hρB : Bdd ρ := by
    refine ⟨A + B, fun h => ?_⟩
    rw [hρ]
    split_ifs
    · rw [abs_of_nonneg hA]
      linarith
    · rw [abs_of_nonneg hB]
      linarith
  have haφ : ∀ h, a (φ h) = a h := by
    intro h
    rw [hφ]
    split_ifs
    · exact hu h
    · exact hd h
    · rfl
  have hG' : Summable fun h => ν h * (ρ h * (G (φ h) - G h)) := by
    refine summable_edge hinv hb hρB ?_ hG
    have e : ∀ h, ν h * (ρ h * (a (φ h) - a h)) = 0 := fun h => by
      rw [haφ, sub_self, mul_zero, mul_zero]
    simp only [e]
    exact summable_zero
  have hpos : 0 ≤ ∑' h, ν h * (ρ h * ((F (φ h) - F h) * (G (φ h) - G h))) := by
    refine tsum_nonneg fun h => ?_
    by_cases h1 : T h
    · by_cases h2 : S h
      · have k := (hS h h1 h2).2.1
        rw [(c1 h h1 h2).1, (c1 h h1 h2).2]
        exact mul_nonneg (hν h) (mul_nonneg hA
          (mul_nonneg (sub_nonneg.2 (mF k)) (sub_nonneg.2 (mG k))))
      · have k := (hS' h h1 h2).2.1
        rw [(c2 h h1 h2).1, (c2 h h1 h2).2]
        exact mul_nonneg (hν h) (mul_nonneg hB
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (mF k)) (sub_nonpos.2 (mG k))))
    · rw [h0 h h1, zero_mul]
  rw [(hasSum_edge hinv hb hF hG').tsum_eq] at hpos
  refine ⟨hG'.congr fun h => (e1 h).symm, ?_⟩
  rw [tsum_congr e2]
  linarith

end Pairs

namespace Front

/-! ### Flips -/

theorem flip_flip (y : ℤ) (h : Front) : (h.flip y).flip y = h := by
  refine ext_iff'.2 fun z ↦ ?_
  by_cases hz : z = y
  · subst hz
    have h1 : z + 1 ≠ z := by omega
    have h2 : z - 1 ≠ z := by omega
    rw [flip_self, flip_of_ne h1, flip_of_ne h2, flip_self]
    ring
  · rw [flip_of_ne hz, flip_of_ne hz]

/-- Of the two moves at a site one is the flip, and the other one does nothing. -/
theorem up_down_cases (y : ℤ) (h : Front) :
    (h.up y = h.flip y ∧ h.down y = h) ∨ (h.up y = h ∧ h.down y = h.flip y) := by
  unfold up down
  by_cases h1 : h.Valley y
  · have h2 : ¬ h.Peak y := fun h3 ↦ by
      have e1 := h1.1
      have e2 := h3.1
      omega
    rw [if_pos h1, if_neg h2]
    exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : h.Peak y
    · rw [if_neg h1, if_pos h2]
      exact Or.inr ⟨rfl, rfl⟩
    · have h3 : h.flip y = h := by
        refine ext_iff'.2 fun z ↦ ?_
        by_cases hz : z = y
        · subst hz
          have e1 : ¬ (h (z + 1) = h z + 1 ∧ h (z - 1) = h z + 1) := h1
          have e2 : ¬ (h (z + 1) = h z - 1 ∧ h (z - 1) = h z - 1) := h2
          have s1 := h.step z
          have s2 := h.step_left z
          rw [flip_self]
          omega
        · rw [flip_of_ne hz]
      rw [if_neg h1, if_neg h2, h3]
      exact Or.inl ⟨rfl, rfl⟩

theorem up_add_down (y : ℤ) (G : Front → ℝ) (h : Front) :
    G (h.up y) - G h + (G (h.down y) - G h) = G (h.flip y) - G h := by
  rcases up_down_cases y h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> ring

theorem flipDiff_mul (y : ℤ) (F G : Front → ℝ) (h : Front) :
    flipDiff y F h * flipDiff y G h = (F (h.flip y) - F h) * (G (h.flip y) - G h) := by
  unfold flipDiff
  rcases up_down_cases y h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2]
    ring

end Front

theorem boxWeight_flip {N : ℕ} (a b : ℝ) (y : Inner N) (h : Front) :
    boxWeight N a b (h.flip y) = boxWeight N a b h := by
  have hy := mem_Ioo.1 y.2
  exact boxWeight_congr a b fun z hz ↦ Front.flip_of_ne (by omega) h

/-- **The form of one flip.** -/
theorem hasSum_flip {N : ℕ} {a b : ℝ} (y : Inner N) {F G : Front → ℝ} (hF : Sign.Bdd F)
    (hG : Summable fun h ↦ boxWeight N a b h * (G (h.flip y) - G h)) :
    HasSum (fun h ↦ boxWeight N a b h * (flipDiff y F h * flipDiff y G h))
      (-(2 * ∑' h, boxWeight N a b h * (F h * (G (h.flip y) - G h)))) := by
  have h1 := Sign.hasSum_edge (ν := boxWeight N a b) (ρ := fun _ ↦ 1) (φ := Front.flip y)
    (Front.flip_flip y) (fun h ↦ by rw [boxWeight_flip]) hF (G := G) (by simpa only [one_mul] using hG)
  simp only [one_mul] at h1
  simp only [Front.flipDiff_mul]
  exact h1

/-! ### The moves at the ends -/

theorem boxWeight_of_tidy {N : ℕ} (a b : ℝ) {h : Front} (ht : Tidy N h) :
    boxWeight N a b h =
      Real.exp (b * h N - a * h (-N)) / ((2 * Real.cosh a) ^ N * (2 * Real.cosh b) ^ N) :=
  if_pos ht

/-- On the left of the box the front alternates. -/
theorem Tidy.left {N : ℕ} {h : Front} (ht : Tidy N h) {x : ℤ} (hx : x ≤ -N) :
    h x = h (-N) + (Front.zigzag x - Front.zigzag (-N)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, x = -N - r := ⟨(-N - x).toNat, by omega⟩
  clear hx
  simp only [Front.zigzag_eq]
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ht (-N - ((r + 1 : ℕ) : ℤ)) (Or.inl (by omega))
    have e : -(N : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = -N - (r : ℤ) := by
      push_cast
      ring
    rw [e, ih] at h1
    split_ifs at h1 with h2
    · have h3 := Int.even_iff.1 h2
      omega
    · have h3 := Int.odd_iff.1 (Int.not_even_iff_odd.1 h2)
      omega

/-- On the right of the box the front alternates. -/
theorem Tidy.right {N : ℕ} {h : Front} (ht : Tidy N h) {x : ℤ} (hx : (N : ℤ) ≤ x) :
    h x = h N + (Front.zigzag x - Front.zigzag N) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, x = N + r := ⟨(x - N).toNat, by omega⟩
  clear hx
  simp only [Front.zigzag_eq]
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ht (N + (r : ℤ)) (Or.inr (by omega))
    have e : (N : ℤ) + ((r + 1 : ℕ) : ℤ) = N + (r : ℤ) + 1 := by
      push_cast
      ring
    rw [e, h1, ih]
    split_ifs with h2
    · have h3 := Int.even_iff.1 h2
      omega
    · have h3 := Int.odd_iff.1 (Int.not_even_iff_odd.1 h2)
      omega

theorem tidy_liftLeft {N : ℕ} (hN : 0 < N) (s : ℤ) {h : Front} (ht : Tidy N h) :
    Tidy N (h.liftLeft (-N) s) := by
  intro x hx
  rw [Front.liftLeft_apply, Front.liftLeft_apply]
  rcases hx with hx | hx
  · rw [if_pos hx.le, if_pos (by omega)]
    simp only [Front.zigzag_eq]
    split_ifs with h1 h2 h2
    · have h3 := Int.even_iff.1 h2
      omega
    · have h3 := Int.odd_iff.1 (Int.not_even_iff_odd.1 h2)
      omega
    · have h3 := Int.even_iff.1 h2
      omega
    · have h3 := Int.odd_iff.1 (Int.not_even_iff_odd.1 h2)
      omega
  · rw [if_neg (by omega), if_neg (by omega)]
    exact ht x (Or.inr hx)

theorem tidy_liftRight {N : ℕ} (hN : 0 < N) (s : ℤ) {h : Front} (ht : Tidy N h) :
    Tidy N (h.liftRight N s) := by
  intro x hx
  rw [Front.liftRight_apply, Front.liftRight_apply]
  rcases hx with hx | hx
  · rw [if_neg (by omega), if_neg (by omega)]
    exact ht x (Or.inl hx)
  · rw [if_pos hx, if_pos (by omega)]
    simp only [Front.zigzag_eq]
    split_ifs with h1 h2 h2
    · have h3 := Int.even_iff.1 h2
      omega
    · have h3 := Int.odd_iff.1 (Int.not_even_iff_odd.1 h2)
      omega
    · have h3 := Int.even_iff.1 h2
      omega
    · have h3 := Int.odd_iff.1 (Int.not_even_iff_odd.1 h2)
      omega

/-- A move of the left end: what it does to a tidy front, and to its weight. -/
theorem liftLeft_facts {N : ℕ} (hN : 0 < N) (a b : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) {h : Front}
    (ht : Tidy N h) (h1 : h (-N + 1) = h (-N) + s) :
    h.liftLeft (-N) (-s) = h ∧ (h.liftLeft (-N) s) (-N) = h (-N) + 2 * s ∧
      (h.liftLeft (-N) s) (-N + 1) = h (-N + 1) ∧
      (h.liftLeft (-N) s).liftLeft (-N) (-s) = h ∧
      boxWeight N a b (h.liftLeft (-N) s) * stepUp (s * a) =
        boxWeight N a b h * stepUp (-(s * a)) := by
  have e1 : (h.liftLeft (-N) s) (-N) = h (-N) + 2 * s := by
    rw [Front.liftLeft_apply, if_pos le_rfl, if_pos h1]
    ring
  have e2 : (h.liftLeft (-N) s) (-N + 1) = h (-N + 1) := by
    rw [Front.liftLeft_apply, if_neg (by omega)]
  have e3 : (h.liftLeft (-N) s) N = h N := by
    rw [Front.liftLeft_apply, if_neg (by omega)]
  refine ⟨?_, e1, e2, ?_, ?_⟩
  · refine Front.ext_iff'.2 fun x ↦ ?_
    rw [Front.liftLeft_apply]
    by_cases hx : x ≤ -N
    · rw [if_pos hx, if_neg (by omega), Tidy.left ht hx]
      ring
    · rw [if_neg hx]
  · refine Front.ext_iff'.2 fun x ↦ ?_
    rw [Front.liftLeft_apply]
    by_cases hx : x ≤ -N
    · rw [if_pos hx, e1, e2, if_pos (by omega), Tidy.left ht hx]
      ring
    · rw [if_neg hx, Front.liftLeft_apply, if_neg hx]
  · rw [boxWeight_of_tidy a b (tidy_liftLeft hN s ht), boxWeight_of_tidy a b ht, e1, e3]
    unfold stepUp
    rw [Real.cosh_neg, div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- A move of the right end: what it does to a tidy front, and to its weight. -/
theorem liftRight_facts {N : ℕ} (hN : 0 < N) (a b : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) {h : Front}
    (ht : Tidy N h) (h1 : h (N - 1) = h N + s) :
    h.liftRight N (-s) = h ∧ (h.liftRight N s) N = h N + 2 * s ∧
      (h.liftRight N s) (N - 1) = h (N - 1) ∧
      (h.liftRight N s).liftRight N (-s) = h ∧
      boxWeight N a b (h.liftRight N s) * stepUp (-(s * b)) =
        boxWeight N a b h * stepUp (s * b) := by
  have e1 : (h.liftRight N s) N = h N + 2 * s := by
    rw [Front.liftRight_apply, if_pos le_rfl, if_pos h1]
    ring
  have e2 : (h.liftRight N s) (N - 1) = h (N - 1) := by
    rw [Front.liftRight_apply, if_neg (by omega)]
  have e3 : (h.liftRight N s) (-N) = h (-N) := by
    rw [Front.liftRight_apply, if_neg (by omega)]
  refine ⟨?_, e1, e2, ?_, ?_⟩
  · refine Front.ext_iff'.2 fun x ↦ ?_
    rw [Front.liftRight_apply]
    by_cases hx : (N : ℤ) ≤ x
    · rw [if_pos hx, if_neg (by omega), Tidy.right ht hx]
      ring
    · rw [if_neg hx]
  · refine Front.ext_iff'.2 fun x ↦ ?_
    rw [Front.liftRight_apply]
    by_cases hx : (N : ℤ) ≤ x
    · rw [if_pos hx, e1, e2, if_pos (by omega), Tidy.right ht hx]
      ring
    · rw [if_neg hx, Front.liftRight_apply, if_neg hx]
  · rw [boxWeight_of_tidy a b (tidy_liftRight hN s ht), boxWeight_of_tidy a b ht, e1, e3]
    unfold stepUp
    rw [Real.cosh_neg, div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring

end FiniteRangeExclusion.Growth.Sign
