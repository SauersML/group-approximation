/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.Cells

/-!
# A walk in a tube lies above the given start: one side

This file has no probability in it.  Read a start `k` from the site `0` outward, on the scale `ρ`:
it is close to `F` up to the distance `b + 2` and has linear growth with the constant `A`.  The
function that a walk is made to follow is `lifted`: a little above `F` up to the distance `b`, and
then rising steeply, so that at the distance `b + 1` it is far above every start with this growth.
A walk with the weight of a tube around it that behaves

* is above the start everywhere, also beyond the tube, where its slope is larger than `A`;
* is close to the start up to the distance `b`;
* has linear growth, with a constant that depends on `A` only.
-/

@[expose] public section


set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Starts

open Walk

/-- The function to be followed: a little above `F`, and steeply rising beyond `b`. -/
noncomputable def lifted (D H : ℝ) (b : ℕ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t + 6 * D + H * max 0 (t - b)

/-- The numbers of a tube that fit together: `D` is the precision, `b` the length, `H` the height
that is gained at the end, `K` the number of cells in each unit of length, and `M` the Lipschitz
constant of the function that is followed. -/
structure Numbers (A M D L H ρ : ℝ) (b K : ℕ) : Prop where
  A0 : 0 ≤ A
  D0 : 0 < D
  D1 : D ≤ 1
  L0 : 0 ≤ L
  Lb : L ≤ b
  H_eq : H = 4 * A * (b + 3) + 2 * L
  K0 : 0 < K
  M0 : 0 ≤ M
  mesh : M * (1 / K + 1 / ρ ^ 2) ≤ D
  ρ2 : 2 ≤ ρ

/-- One side of a start `k` with the limit `F`, the function `φ` that is followed on this side, and
the marks `X`. -/
structure Side (A M D H ρ : ℝ) (b K : ℕ) (F φ : ℝ → ℝ) (k : ℕ → ℝ) (X : ℕ → ℕ) : Prop where
  F_le : ∀ t, 0 ≤ t → |F t| ≤ A * (1 + t)
  φ_lip : ∀ x y, |φ x - φ y| ≤ M * |x - y|
  φ_near : ∀ t : ℝ, 0 ≤ t → t ≤ b + 2 → |φ t - lifted D H b F t| ≤ D
  k_near : ∀ x : ℕ, (x : ℝ) ≤ (b + 2) * ρ ^ 2 → |k x / ρ - F (x / ρ ^ 2)| ≤ D
  k_le : ∀ x : ℕ, |k x| ≤ A * ρ * (1 + x / ρ ^ 2)
  mono : Monotone X
  zero : X 0 = 0
  near : ∀ j : ℕ, |(X j : ℝ) - j * (ρ ^ 2 / K)| ≤ 1

/-- The tube on one side, around the values of `φ` at the multiples of `1 / K`. -/
noncomputable def sideCells (b K : ℕ) (φ : ℝ → ℝ) (X : ℕ → ℕ) : List (ℕ × ℝ) :=
  cells X (fun j ↦ φ ((j + 1 : ℕ) / K) - φ ((j : ℕ) / K)) 0 ((b + 1) * K)

variable {A M D L H ρ v : ℝ} {b K : ℕ} {F φ : ℝ → ℝ} {k : ℕ → ℝ} {X : ℕ → ℕ} {l : List Bool}

/-- Up to the end of the tube the walk is close to the function that it follows. -/
theorem near_lifted (hN : Numbers A M D L H ρ b K) (hS : Side A M D H ρ b K F φ k X)
    (h : tube ρ (D / ((b + 1 : ℕ) * K)) (sideCells b K φ X) l ≠ 0)
    (hB : Behaves (Ends A L ρ) ρ D (sideCells b K φ X) l) (hv : |v / ρ - φ 0| ≤ D) {x : ℕ}
    (hx : x ≤ X ((b + 1) * K)) :
    |(v + rise (l.take x)) / ρ - lifted D H b F (x / ρ ^ 2)| ≤ 5 * D ∧ (x : ℝ) / ρ ^ 2 ≤ b + 2 := by
  have hρ : 0 < ρ := by linarith [hN.ρ2]
  have hK : (0 : ℝ) < K := by exact_mod_cast hN.K0
  have hD := hN.D0
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ρ ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    positivity
  have hw1 : w * ρ ^ 2 = 1 := by
    rw [hw]
    exact div_mul_cancel₀ _ (pow_pos hρ 2).ne'
  have hw2 : w ≤ 1 := by
    have h1 : 2 * 2 ≤ ρ * ρ := mul_le_mul hN.ρ2 hN.ρ2 zero_le_two hρ.le
    rw [hw, div_le_one (pow_pos hρ 2), sq]
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / (K : ℝ) := ⟨_, rfl⟩
  have hκ1 : κ * K = 1 := by
    rw [hκ]
    exact div_mul_cancel₀ _ hK.ne'
  have ediv : ∀ z : ℝ, z / ρ ^ 2 = z * w := fun z ↦ by rw [hw, mul_one_div]
  have eK : ∀ z : ℝ, z / K = z * κ := fun z ↦ by rw [hκ, mul_one_div]
  have hJ : 0 < (b + 1) * K := Nat.mul_pos (Nat.succ_pos b) hN.K0
  have hη : 0 < D / (((b + 1 : ℕ) : ℝ) * K) := by positivity
  obtain ⟨J, hJ'⟩ : ∃ J, (b + 1) * K = J + 1 := ⟨(b + 1) * K - 1, by omega⟩
  have hx' : x ≤ X (J + 1) := by rwa [← hJ']
  obtain ⟨j, hj, h1, h2⟩ := exists_cell hS.zero x J hx'
  have h3 : |(rise (l.take (X j)) : ℝ) / ρ - (φ ((j : ℕ) / K) - φ ((0 : ℕ) / K))| ≤
      j * (D / (((b + 1 : ℕ) : ℝ) * K)) :=
    marks (s := fun j ↦ φ ((j : ℕ) / K)) hS.mono hS.zero hη h j (by omega)
  rw [Nat.cast_zero, zero_div] at h3
  have hB' : Behaves (Ends A L ρ) ρ D (sideCells b K φ X) (l.drop (X 0)) := by
    rwa [hS.zero, List.drop_zero]
  have h4 := (behaves_cells hS.mono hB').1 j (Nat.zero_le j) (by omega) x h1 h2
  have h3' : |(rise (l.take (X j)) : ℝ) / ρ - (φ (j / K) - φ 0)| ≤ D := by
    refine h3.trans ?_
    have h5 : (j : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * K := by
      rw [← Nat.cast_mul]
      exact_mod_cast (by omega : j ≤ (b + 1) * K)
    have h6 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) * K := by positivity
    rw [← mul_div_assoc, div_le_iff₀ h6, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 hD.le
  have h4' : |(rise (l.take x) : ℝ) / ρ - rise (l.take (X j)) / ρ| ≤ D := by
    rw [← sub_div, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    exact h4.le
  -- where `x` is
  have h5 : (j : ℝ) * κ - w ≤ x * w := by
    have h6 := (abs_le.1 (hS.near j)).1
    have h7 : (X j : ℝ) ≤ x := by exact_mod_cast h1
    have h8 : ((j : ℝ) * (ρ ^ 2 * κ) - 1) * w ≤ x * w := by
      refine mul_le_mul_of_nonneg_right ?_ hw0.le
      rw [eK] at h6
      linarith
    have h9 : ((j : ℝ) * (ρ ^ 2 * κ) - 1) * w = j * κ - w := by
      linear_combination (j * κ) * hw1
    linarith
  have h6 : (x : ℝ) * w ≤ j * κ + κ + w := by
    have h6 := (abs_le.1 (hS.near (j + 1))).2
    have h7 : (x : ℝ) ≤ X (j + 1) := by exact_mod_cast h2
    have h8 : (x : ℝ) * w ≤ (((j + 1 : ℕ) : ℝ) * (ρ ^ 2 * κ) + 1) * w := by
      refine mul_le_mul_of_nonneg_right ?_ hw0.le
      rw [eK] at h6
      linarith
    have h9 : (((j + 1 : ℕ) : ℝ) * (ρ ^ 2 * κ) + 1) * w = j * κ + κ + w := by
      rw [Nat.cast_add_one]
      linear_combination ((j + 1) * κ) * hw1
    linarith
  have h7 : (x : ℝ) / ρ ^ 2 ≤ b + 2 := by
    have h6 := (abs_le.1 (hS.near ((b + 1) * K))).2
    have h7 : (x : ℝ) ≤ X ((b + 1) * K) := by exact_mod_cast hx
    have h8 : (x : ℝ) * w ≤ ((((b + 1) * K : ℕ) : ℝ) * (ρ ^ 2 * κ) + 1) * w := by
      refine mul_le_mul_of_nonneg_right ?_ hw0.le
      rw [eK] at h6
      linarith
    have h9 : ((((b + 1) * K : ℕ) : ℝ) * (ρ ^ 2 * κ) + 1) * w = b + 1 + w := by
      push_cast
      linear_combination ((b + 1) * κ * K) * hw1 + (b + 1) * hκ1
    rw [ediv]
    linarith
  have h8 : |φ (j / K) - φ (x / ρ ^ 2)| ≤ D := by
    refine (hS.φ_lip _ _).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hN.M0) hN.mesh)
    rw [ediv, eK, ← hκ, ← hw]
    have h9 : 0 < κ := by
      rw [hκ]
      positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h9 := hS.φ_near ((x : ℝ) / ρ ^ 2) (by positivity) h7
  refine ⟨?_, h7⟩
  rw [add_div]
  have a1 := abs_le.1 hv
  have a2 := abs_le.1 h3'
  have a3 := abs_le.1 h4'
  have a4 := abs_le.1 h8
  have a5 := abs_le.1 h9
  exact abs_le.2 ⟨by linarith [a1.1, a2.1, a3.1, a4.1, a5.1],
    by linarith [a1.2, a2.2, a3.2, a4.2, a5.2]⟩

/-- The growth constant of the corner. -/
def growthOf (A : ℝ) : ℝ :=
  26 * A + 14

/-- **What a tube is good for.** -/
theorem above_start (hN : Numbers A M D L H ρ b K) (hS : Side A M D H ρ b K F φ k X)
    (h : tube ρ (D / ((b + 1 : ℕ) * K)) (sideCells b K φ X) l ≠ 0)
    (hB : Behaves (Ends A L ρ) ρ D (sideCells b K φ X) l) (hv : |v / ρ - φ 0| ≤ D) {x : ℕ}
    (hx : x ≤ l.length) :
    k x ≤ v + rise (l.take x) ∧
      ((x : ℝ) ≤ b * ρ ^ 2 → v + rise (l.take x) ≤ k x + 12 * D * ρ) ∧
      |v + rise (l.take x)| ≤ growthOf A * ρ * (1 + x / ρ ^ 2) := by
  have hρ : 0 < ρ := by linarith [hN.ρ2]
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hA := hN.A0
  have hD := hN.D0
  have hD1 := hN.D1
  have hL := hN.L0
  have hLb := hN.Lb
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hAb := mul_nonneg hA hb
  have hH := hN.H_eq
  have hH0 : 0 ≤ H := by
    rw [hH]
    positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (x : ℝ) / ρ ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    positivity
  have hAt := mul_nonneg hA ht0
  have hxt : (x : ℝ) = t * ρ ^ 2 := by
    rw [ht]
    exact (div_mul_cancel₀ _ hρ2.ne').symm
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (v + rise (l.take x)) / ρ := ⟨_, rfl⟩
  have hV' : v + rise (l.take x) = V * ρ := by
    rw [hV]
    exact (div_mul_cancel₀ _ hρ.ne').symm
  obtain ⟨kx, hkx⟩ : ∃ kx : ℝ, kx = k x / ρ := ⟨_, rfl⟩
  have hkx' : k x = kx * ρ := by
    rw [hkx]
    exact (div_mul_cancel₀ _ hρ.ne').symm
  have hk : |kx| ≤ A * (1 + t) := by
    rw [hkx, abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    refine (hS.k_le x).trans (le_of_eq ?_)
    rw [← ht]
    ring
  have hk1 := abs_le.1 hk
  rw [← ht]
  -- the three claims on the scale of the walk
  suffices hs : kx ≤ V ∧ (t ≤ b → V ≤ kx + 12 * D) ∧ V ≤ growthOf A * (1 + t) by
    obtain ⟨s1, s2, s3⟩ := hs
    rw [hV', hkx']
    refine ⟨mul_le_mul_of_nonneg_right s1 hρ.le, fun h1 ↦ ?_, ?_⟩
    · have h2 : t ≤ b := by
        rw [ht]
        exact (div_le_iff₀ hρ2).2 h1
      have h3 := mul_le_mul_of_nonneg_right (s2 h2) hρ.le
      linarith
    · have h4 : |V| ≤ growthOf A * (1 + t) := by
        refine abs_le.2 ⟨?_, s3⟩
        unfold growthOf
        linarith [hk1.1]
      rw [abs_mul, abs_of_pos hρ]
      have h5 := mul_le_mul_of_nonneg_right h4 hρ.le
      linarith
  unfold growthOf
  by_cases hxJ : x ≤ X ((b + 1) * K)
  · -- inside the tube
    obtain ⟨h1, h2⟩ := near_lifted hN hS h hB hv hxJ
    rw [← ht] at h1 h2
    rw [← hV] at h1
    unfold lifted at h1
    have h3 := hS.k_near x (by
      rw [hxt]
      exact mul_le_mul_of_nonneg_right h2 hρ2.le)
    rw [← hkx, ← ht] at h3
    have a1 := abs_le.1 h1
    have a3 := abs_le.1 h3
    have a4 := abs_le.1 (hS.F_le t ht0)
    have hm := mul_nonneg hH0 (le_max_left 0 (t - b))
    refine ⟨by linarith [a1.1, a3.2], fun h4 ↦ ?_, ?_⟩
    · have h5 : max 0 (t - (b : ℝ)) = 0 := max_eq_left (by linarith)
      rw [h5, mul_zero] at a1
      linarith [a1.2, a3.1]
    · by_cases h4 : t ≤ b
      · have h5 : max 0 (t - (b : ℝ)) = 0 := max_eq_left (by linarith)
        rw [h5, mul_zero] at a1
        linarith [a1.2, a4.2]
      · have h5 : max 0 (t - (b : ℝ)) = t - b := max_eq_right (by linarith)
        have h6 : H * (t - b) ≤ H * 2 := mul_le_mul_of_nonneg_left (by linarith) hH0
        have h7 : A * b ≤ A * t := mul_le_mul_of_nonneg_left (by linarith) hA
        rw [h5] at a1
        rw [hH] at h6
        rw [hH] at a1
        linarith [a1.2, a4.2]
  · -- beyond the tube
    obtain ⟨m, hm⟩ : ∃ m, m = X ((b + 1) * K) := ⟨_, rfl⟩
    rw [← hm] at hxJ
    have hmx : m ≤ x := by omega
    obtain ⟨h1, h2⟩ := near_lifted hN hS h hB hv (x := m) hm.le
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (m : ℝ) / ρ ^ 2 := ⟨_, rfl⟩
    have hmr : (m : ℝ) = r * ρ ^ 2 := by
      rw [hr]
      exact (div_mul_cancel₀ _ hρ2.ne').symm
    have hr0 : 0 ≤ r := by
      rw [hr]
      positivity
    obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℝ, V₀ = (v + rise (l.take m)) / ρ := ⟨_, rfl⟩
    rw [← hr] at h1 h2
    rw [← hV₀] at h1
    unfold lifted at h1
    -- the end of the tube is near `b + 1`
    have hrb : (b : ℝ) + 1 / 2 ≤ r := by
      have h3 := (abs_le.1 (hS.near ((b + 1) * K))).1
      have hK : (0 : ℝ) < K := by exact_mod_cast hN.K0
      have h4 : (((b + 1) * K : ℕ) : ℝ) * (ρ ^ 2 / K) = (b + 1) * ρ ^ 2 := by
        have h5 : (K : ℝ) * (ρ ^ 2 / K) = ρ ^ 2 := by
          rw [← mul_div_assoc, mul_comm, mul_div_assoc, div_self hK.ne', mul_one]
        push_cast
        linear_combination (b + 1) * h5
      have h5 : 2 * 2 ≤ ρ * ρ := mul_le_mul hN.ρ2 hN.ρ2 zero_le_two hρ.le
      rw [h4, ← hm] at h3
      rw [hr, le_div_iff₀ hρ2]
      rw [sq] at h3 ⊢
      linarith
    -- the steps after the tube
    have hB' : Behaves (Ends A L ρ) ρ D (sideCells b K φ X) (l.drop (X 0)) := by
      rwa [hS.zero, List.drop_zero]
    have hE := (behaves_cells hS.mono hB').2
    rw [Nat.zero_add, ← hm] at hE
    have h3 := hE (x - m) (by
      rw [List.length_drop]
      omega)
    rw [rise_between l hmx, Int.cast_sub, Nat.cast_sub hmx, hxt, hmr] at h3
    have e1 : ∀ c : ℝ, c * (t * ρ ^ 2 - r * ρ ^ 2) / ρ = c * (t - r) * ρ := fun c ↦ by
      rw [div_eq_iff hρ.ne']
      ring
    rw [e1, e1] at h3
    have e2 : ((rise (l.take x) : ℝ) - rise (l.take m)) = (V - V₀) * ρ := by
      have h4 : v + rise (l.take m) = V₀ * ρ := by
        rw [hV₀]
        exact (div_mul_cancel₀ _ hρ.ne').symm
      linear_combination hV' - h4
    rw [e2] at h3
    have h4 : A * (t - r) - L < V - V₀ := by
      refine lt_of_mul_lt_mul_right (?_ : (A * (t - r) - L) * ρ < (V - V₀) * ρ) hρ.le
      linarith [h3.1]
    have h5 : V - V₀ < (A + 1 + 1) * (t - r) + L := by
      refine lt_of_mul_lt_mul_right (?_ : (V - V₀) * ρ < ((A + 1 + 1) * (t - r) + L) * ρ) hρ.le
      linarith [h3.2]
    have htr : r ≤ t := by
      rw [hr, ht]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmx) hρ2.le
    have h6 : max 0 (r - (b : ℝ)) = r - b := max_eq_right (by linarith)
    rw [h6] at h1
    have a1 := abs_le.1 h1
    have a4 := abs_le.1 (hS.F_le r hr0)
    have h7 : H * (1 / 2) ≤ H * (r - b) := mul_le_mul_of_nonneg_left (by linarith) hH0
    have h8 : H * (r - b) ≤ H * 2 := mul_le_mul_of_nonneg_left (by linarith) hH0
    have h9 : A * r ≤ A * (b + 2) := mul_le_mul_of_nonneg_left h2 hA
    have h10 : A * b ≤ A * r := mul_le_mul_of_nonneg_left (by linarith) hA
    have h11 : A * r ≤ A * t := mul_le_mul_of_nonneg_left htr hA
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = H * (r - b) := ⟨_, rfl⟩
    rw [← hy] at a1 h7 h8
    rw [hH] at h7 h8
    refine ⟨by linarith [a1.1, a4.1, hk1.2], fun h12 ↦ ?_, by linarith [a1.2, a4.2]⟩
    exfalso
    linarith

end FiniteRangeExclusion.Growth.Starts
