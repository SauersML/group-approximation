/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Upper
public import Mathlib.Data.Int.Interval

/-!
# From a point to all places of a cell

Let a cell consist of the places at a distance of at most `L ^ k` from a place `c`, and let `x` be a
point at the time distance `B * L ^ k` from it, in a direction well inside the cone.  Then the
*largest* excess of a way between `x` and the places of the cell is as large as that of one way: its
high moments are at most a constant times the powers of the unit (`Cone.exists_cell`).

It is enough to compare two scales.  Cover the cell of radius `L ^ (k + 1)` by `2 * L + 1` cells of
radius `L ^ k`, and go from `x` to one point near each of them first.  This costs `2 * L + 1` single
ways, and what remains is the same question for the smaller cells, whose unit is smaller by the
factor `L ^ (-(β - ε))`.  For high moments this outweighs the number of cells (`Fan.cell`).

The argument is the same for ways to a cell and for ways from a cell.  `Fan` lists what is used.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open Finset (range)

namespace KExclusionFlux.KExclusion.Price

/-! ### The largest value in a cell -/

/-- The largest of the numbers `max (f z) 0` for the places `z` at a distance of at most `s` from
`c`. -/
noncomputable def cellMax (f : ℤ → ℝ) (c : ℤ) (s : ℕ) : ℝ :=
  (Finset.Icc (c - s) (c + s)).sup' ⟨c, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ fun z ↦ max (f z) 0

theorem mem_cell {c z : ℤ} {s : ℕ} : z ∈ Finset.Icc (c - s) (c + s) ↔ |z - c| ≤ s := by
  rw [Finset.mem_Icc, abs_le]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    exact ⟨by omega, by omega⟩

theorem max_le_cellMax (f : ℤ → ℝ) {c z : ℤ} {s : ℕ} (h : |z - c| ≤ s) :
    max (f z) 0 ≤ cellMax f c s :=
  Finset.le_sup' (fun z ↦ max (f z) 0) (mem_cell.2 h)

theorem le_cellMax (f : ℤ → ℝ) {c z : ℤ} {s : ℕ} (h : |z - c| ≤ s) : f z ≤ cellMax f c s :=
  (le_max_left _ _).trans (max_le_cellMax f h)

theorem exists_eq_cellMax (f : ℤ → ℝ) (c : ℤ) (s : ℕ) :
    ∃ z, |z - c| ≤ s ∧ cellMax f c s = max (f z) 0 := by
  obtain ⟨z, h₁, h₂⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc (c - s) (c + s))
    ⟨c, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ fun z ↦ max (f z) 0
  exact ⟨z, mem_cell.1 h₁, h₂⟩

theorem cellMax_nonneg (f : ℤ → ℝ) (c : ℤ) (s : ℕ) : 0 ≤ cellMax f c s := by
  obtain ⟨z, -, h⟩ := exists_eq_cellMax f c s
  rw [h]
  exact le_max_right _ _

theorem cellMax_le {f : ℤ → ℝ} {c : ℤ} {s : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z, |z - c| ≤ s → f z ≤ b) : cellMax f c s ≤ b := by
  obtain ⟨z, h₁, h₂⟩ := exists_eq_cellMax f c s
  rw [h₂]
  exact max_le (h z h₁) hb

theorem cellMax_congr {f f' : ℤ → ℝ} {c : ℤ} {s : ℕ}
    (h : ∀ z, |z - c| ≤ s → max (f z) 0 = max (f' z) 0) : cellMax f c s = cellMax f' c s := by
  obtain ⟨z, h₁, h₂⟩ := exists_eq_cellMax f c s
  obtain ⟨z', h₁', h₂'⟩ := exists_eq_cellMax f' c s
  refine le_antisymm ?_ ?_
  · rw [h₂, h z h₁]
    exact max_le_cellMax f' h₁
  · rw [h₂', ← h z' h₁']
    exact max_le_cellMax f h₁'

theorem cellMax_add (f : ℤ → ℝ) (c u : ℤ) (s : ℕ) :
    cellMax (fun z ↦ f (z + u)) c s = cellMax f (c + u) s := by
  refine le_antisymm ?_ ?_
  · refine cellMax_le (cellMax_nonneg _ _ _) fun z hz ↦ le_cellMax f ?_
    rwa [add_sub_add_right_eq_sub]
  · refine cellMax_le (cellMax_nonneg _ _ _) fun z hz ↦ ?_
    have h₁ : f (z - u + u) ≤ cellMax (fun z ↦ f (z + u)) c s :=
      le_cellMax (fun z ↦ f (z + u)) (by
        have h₂ : z - u - c = z - (c + u) := by ring
        rwa [h₂])
    rwa [sub_add_cancel] at h₁

theorem cellMax_pow_le_sum (f : ℤ → ℝ) (c : ℤ) (s q : ℕ) :
    cellMax f c s ^ q ≤ ∑ z ∈ Finset.Icc (c - s) (c + s), max (f z) 0 ^ q := by
  obtain ⟨z, h₁, h₂⟩ := exists_eq_cellMax f c s
  rw [h₂]
  exact Finset.single_le_sum (f := fun z ↦ max (f z) 0 ^ q)
    (fun z _ ↦ pow_nonneg (le_max_right _ _) q) (mem_cell.2 h₁)

theorem hasMoments_cellMax {X : ℤ → Blocks → ℝ} (h : ∀ z, HasMoments (X z)) (c : ℤ) (s : ℕ) :
    HasMoments fun ω ↦ cellMax (fun z ↦ X z ω) c s := by
  have hne : (Finset.Icc (c - s) (c + s)).Nonempty := ⟨c, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hm : Measurable fun ω ↦ cellMax (fun z ↦ X z ω) c s := by
    have h₁ := Finset.measurable_sup' hne (f := fun z ω ↦ max (X z ω) 0) fun z _ ↦
      (h z).1.max measurable_const
    have e : (Finset.Icc (c - s) (c + s)).sup' hne (fun z ω ↦ max (X z ω) 0) =
        fun ω ↦ cellMax (fun z ↦ X z ω) c s := funext fun ω ↦ Finset.sup'_apply hne _ ω
    rwa [e] at h₁
  refine (HasMoments.sum (Finset.Icc (c - s) (c + s)) (F := fun z ω ↦ max (X z ω) 0)
    fun z _ ↦ (h z).max_zero).mono hm fun ω ↦ ?_
  rw [abs_of_nonneg (cellMax_nonneg _ _ _)]
  have h₁ := cellMax_pow_le_sum (fun z ↦ X z ω) c s 1
  simp only [pow_one] at h₁
  exact h₁.trans (le_abs_self _)

/-! ### Two scales -/

/-- What is used about the excesses `X ω s n x z` of ways between a far point `x` and a place `z` of
the cell, for the time `n` between them.  The number `s` tells when the way begins. -/
structure Fan (X : Blocks → ℕ → ℕ → ℤ → ℤ → ℝ) (μ D : ℝ) (q : ℕ) (C : ℝ) (R : ℕ → ℝ) : Prop where
  split : ∀ s n n' : ℕ, ∃ s' s'' : ℕ, ∀ ω x y z,
    X ω s (n + n') x z ≤ X ω s' n x y + X ω s'' n' y z
  moments : ∀ s n x z, HasMoments fun ω ↦ X ω s n x z
  le : ∀ (s n : ℕ) (x z : ℤ), 1 ≤ n → |(z : ℝ) - x - μ * n| ≤ D / 4 * n →
    ∫ ω, max (X ω s n x z) 0 ^ q ∂blockLaw ≤ C * R n ^ q

theorem exists_index {d : ℤ} {L P : ℕ} (hP : 0 < P) (h : |d| ≤ (L * P : ℕ)) :
    ∃ j ∈ Finset.Icc (-(L : ℤ)) L, |d - j * P| ≤ P := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have h₁ := Int.emod_add_mul_ediv d P
  have h₂ := Int.emod_nonneg d hP'.ne'
  have h₃ := Int.emod_lt_of_pos d hP'
  have h₄ := abs_le.1 h
  rw [Nat.cast_mul] at h₄
  obtain ⟨j, hj⟩ : ∃ j, j = d / (P : ℤ) := ⟨_, rfl⟩
  rw [← hj, mul_comm (P : ℤ) j] at h₁
  refine ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · have h₅ : (-(L : ℤ) - 1) * P < j * P := by
      rw [sub_mul, neg_mul, one_mul]
      omega
    have h₆ := lt_of_mul_lt_mul_right h₅ hP'.le
    omega
  · have h₅ : j * P ≤ (L : ℤ) * P := by omega
    exact le_of_mul_le_mul_right h₅ hP'
  · exact abs_le.2 ⟨by omega, by omega⟩

variable {X : Blocks → ℕ → ℕ → ℤ → ℤ → ℝ} {μ D C : ℝ} {q : ℕ} {R : ℕ → ℝ}

/-- **From a point to a cell.** -/
theorem Fan.cell (hF : Fan X μ D q C R) {L B : ℕ} (hL : 4 ≤ L) (hB : 32 ≤ D * B)
    (hR₀ : ∀ n, 1 ≤ n → 0 < R n) (hR : ∀ n n', 1 ≤ n → n ≤ n' → R n ≤ R n') {θ : ℝ}
    (hRL : ∀ n, 1 ≤ n → R n ≤ θ * R (L * n))
    (hθ : ((2 * L + 1 : ℕ) : ℝ) * 2 ^ (q - 1) * θ ^ q ≤ 1 / 2) (hC : 0 ≤ C) (k : ℕ) :
    ∀ (s : ℕ) (x c : ℤ), |(c : ℝ) - x - μ * (B * L ^ k : ℕ)| ≤ D / 8 * (B * L ^ k : ℕ) →
      ∫ ω, cellMax (fun z ↦ X ω s (B * L ^ k) x z) c (L ^ k) ^ q ∂blockLaw ≤
        2 * (((2 * L + 1 : ℕ) : ℝ) * 2 ^ (q - 1) * C) * R (B * L ^ k) ^ q := by
  have hB₀ : 1 ≤ B := by
    by_contra h
    have h₁ : B = 0 := by omega
    rw [h₁, Nat.cast_zero, mul_zero] at hB
    exact absurd hB (by norm_num)
  have hT : ∀ k, 1 ≤ B * L ^ k := fun k ↦ Nat.mul_pos hB₀ (Nat.pow_pos (by omega))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((2 * L + 1 : ℕ) : ℝ) * 2 ^ (q - 1) := ⟨_, rfl⟩
  have hp : (1 : ℝ) ≤ 2 ^ (q - 1) := one_le_pow₀ one_le_two
  have hL' : (9 : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ 2 * L + 1)
  have hK₁ : 9 ≤ K := by
    rw [hK]
    exact hL'.trans (le_mul_of_one_le_right (by linarith) hp)
  have hKC : 0 ≤ K * C := mul_nonneg (by linarith) hC
  rw [← hK] at hθ
  -- numbers that occur in both parts
  have nums : ∀ k, (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) ∧
      32 * ((L ^ k : ℕ) : ℝ) ≤ D * ((B * L ^ k : ℕ) : ℝ) := by
    intro k
    have h₁ : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_pos (by omega) : 0 < L ^ k)
    refine ⟨h₁, ?_⟩
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (by linarith)
  rw [← hK]
  induction k with
  | zero =>
    intro s x c hc
    obtain ⟨h₁, h₂⟩ := nums 0
    obtain ⟨T, hT'⟩ : ∃ T : ℕ, T = B * L ^ 0 := ⟨_, rfl⟩
    have hT₁ : 1 ≤ T := by
      rw [hT']
      exact hT 0
    rw [← hT'] at hc h₂ ⊢
    have hP : 0 ≤ R T ^ q := pow_nonneg (hR₀ T hT₁).le q
    have h₃ : ∀ z ∈ Finset.Icc (c - (L ^ 0 : ℕ)) (c + (L ^ 0 : ℕ)),
        ∫ ω, max (X ω s T x z) 0 ^ q ∂blockLaw ≤ C * R T ^ q := by
      intro z hz
      refine hF.le s T x z hT₁ ?_
      have h₄ : |((z : ℝ) - c)| ≤ ((L ^ 0 : ℕ) : ℝ) := by exact_mod_cast mem_cell.1 hz
      have h₅ : (z : ℝ) - x - μ * T = (z - c) + (c - x - μ * T) := by ring
      rw [h₅]
      refine (abs_add_le _ _).trans ?_
      linarith
    calc ∫ ω, cellMax (fun z ↦ X ω s T x z) c (L ^ 0) ^ q ∂blockLaw
        ≤ ∫ ω, ∑ z ∈ Finset.Icc (c - (L ^ 0 : ℕ)) (c + (L ^ 0 : ℕ)),
            max (X ω s T x z) 0 ^ q ∂blockLaw :=
          integral_mono ((hasMoments_cellMax (fun z ↦ hF.moments s T x z) c _).integrable_pow q)
            (integrable_finsetSum _ fun z _ ↦ (hF.moments s T x z).max_zero.integrable_pow q)
            fun ω ↦ cellMax_pow_le_sum _ _ _ _
      _ = ∑ z ∈ Finset.Icc (c - (L ^ 0 : ℕ)) (c + (L ^ 0 : ℕ)),
            ∫ ω, max (X ω s T x z) 0 ^ q ∂blockLaw :=
          integral_finsetSum _ fun z _ ↦ (hF.moments s T x z).max_zero.integrable_pow q
      _ ≤ ∑ _z ∈ Finset.Icc (c - (L ^ 0 : ℕ)) (c + (L ^ 0 : ℕ)), C * R T ^ q :=
          Finset.sum_le_sum h₃
      _ = 3 * (C * R T ^ q) := by
          have h₄ : (c + (L ^ 0 : ℕ) + 1 - (c - (L ^ 0 : ℕ))).toNat = 3 := by
            rw [pow_zero, Nat.cast_one]
            omega
          rw [Finset.sum_const, Int.card_Icc, h₄, nsmul_eq_mul]
          norm_num
      _ ≤ 2 * (K * C) * R T ^ q := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hP
          have h₄ := mul_le_mul_of_nonneg_right hK₁ hC
          linarith
  | succ k ih =>
    intro s x c hc
    obtain ⟨h₁, h₂⟩ := nums k
    obtain ⟨P, hP⟩ : ∃ P : ℕ, P = L ^ k := ⟨_, rfl⟩
    obtain ⟨T, hT'⟩ : ∃ T : ℕ, T = B * L ^ k := ⟨_, rfl⟩
    have hT₁ : 1 ≤ T := by
      rw [hT']
      exact hT k
    have hP₀ : 0 < P := by
      rw [hP]
      exact Nat.pow_pos (by omega)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (L - 1) * T := ⟨_, rfl⟩
    have hn₁ : 1 ≤ n := by
      rw [hn]
      exact Nat.mul_pos (by omega) hT₁
    have e₁ : B * L ^ (k + 1) = L * T := by
      rw [hT', pow_succ]
      ring
    have e₂ : L * T = n + T := by
      rw [hn]
      have h₃ : L = L - 1 + 1 := by omega
      nth_rw 1 [h₃]
      rw [Nat.succ_mul]
    have e₃ : L ^ (k + 1) = L * P := by
      rw [hP, pow_succ, Nat.mul_comm]
    have hLT : 1 ≤ L * T := Nat.mul_pos (by omega) hT₁
    rw [← hT'] at h₂ ih
    rw [← hP] at h₁ h₂ ih
    rw [e₁] at hc ⊢
    rw [e₃]
    -- real versions
    have r₁ : ((L * T : ℕ) : ℝ) = L * T := Nat.cast_mul L T
    have r₂ : ((n : ℕ) : ℝ) = L * T - T := by
      have h₃ : ((L * T : ℕ) : ℝ) = n + T := by exact_mod_cast e₂
      linarith
    have r₃ : (4 : ℝ) ≤ L := by exact_mod_cast hL
    rw [r₁] at hc
    obtain ⟨s', s'', hs⟩ := hF.split s n T
    -- the smaller cells, and a point near each of them
    obtain ⟨cc, hcc⟩ : ∃ cc : ℤ → ℤ, cc = fun j ↦ c + j * P := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ℤ → ℤ, u = fun j ↦ cc j - ⌊μ * T⌋ := ⟨_, rfl⟩
    have f₁ := Int.floor_le (μ * (T : ℝ))
    have f₂ := Int.lt_floor_add_one (μ * (T : ℝ))
    have hu₁ : ∀ j, (u j : ℝ) = cc j - ⌊μ * T⌋ := fun j ↦ by rw [hu, Int.cast_sub]
    have hcc₁ : ∀ j : ℤ, (cc j : ℝ) = c + j * P := fun j ↦ by
      rw [hcc]
      push_cast
      ring
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = D * T := ⟨_, rfl⟩
    rw [← hW] at h₂
    have w₁ : 4 * W ≤ L * W := mul_le_mul_of_nonneg_right r₃ (by linarith)
    have w₂ : (L : ℝ) * (32 * P) ≤ L * W := mul_le_mul_of_nonneg_left h₂ (by linarith)
    have g₁ : ∀ j ∈ Finset.Icc (-(L : ℤ)) L,
        ∫ ω, max (X ω s' n x (u j)) 0 ^ q ∂blockLaw ≤ C * R (L * T) ^ q := by
      intro j hj
      have h₃ : |(j : ℝ)| ≤ L := by
        have h₄ := Finset.mem_Icc.1 hj
        exact_mod_cast abs_le.2 h₄
      have h₄ : |(j : ℝ) * P| ≤ L * P := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ P)]
        exact mul_le_mul_of_nonneg_right h₃ (by linarith)
      have h₅ : |μ * T - ⌊μ * T⌋| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      refine (hF.le s' n x (u j) hn₁ ?_).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hR₀ n hn₁).le (hR n (L * T) hn₁ (by omega)) q) hC)
      have h₆ : (u j : ℝ) - x - μ * n =
          (c - x - μ * (L * T)) + j * P + (μ * T - ⌊μ * T⌋) := by
        rw [hu₁, hcc₁, r₂]
        ring
      have h₇ : D / 8 * (L * T) = L * W / 8 := by
        rw [hW]
        ring
      have h₈ : D / 4 * (n : ℝ) = (L * W - W) / 4 := by
        rw [r₂, hW]
        ring
      rw [h₆, h₈]
      rw [h₇] at hc
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith
    have g₂ : ∀ j, ∫ ω, cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q ∂blockLaw ≤
        2 * (K * C) * (θ ^ q * R (L * T) ^ q) := by
      intro j
      have h₃ : |(cc j : ℝ) - u j - μ * T| ≤ D / 8 * T := by
        have h₄ : (cc j : ℝ) - u j - μ * T = ⌊μ * T⌋ - μ * T := by
          rw [hu₁]
          ring
        have h₅ : D / 8 * (T : ℝ) = W / 8 := by
          rw [hW]
          ring
        rw [h₄, h₅]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine (ih s'' (u j) (cc j) h₃).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hR₀ T hT₁).le (hRL T hT₁) q
    -- every place of the large cell is in a smaller one
    have pw : ∀ ω, cellMax (fun z ↦ X ω s (L * T) x z) c (L * P) ^ q ≤
        ∑ j ∈ Finset.Icc (-(L : ℤ)) L, 2 ^ (q - 1) * (max (X ω s' n x (u j)) 0 ^ q +
          cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q) := by
      intro ω
      obtain ⟨z, h₃, h₄⟩ := exists_eq_cellMax (fun z ↦ X ω s (L * T) x z) c (L * P)
      obtain ⟨j, hj, h₅⟩ := exists_index hP₀ h₃
      have h₆ : |z - cc j| ≤ P := by
        have h₇ : z - cc j = z - c - j * P := by
          rw [hcc]
          ring
        rwa [h₇]
      have h₇ : max (X ω s (L * T) x z) 0 ≤ max (X ω s' n x (u j)) 0 +
          cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P := by
        have h₈ := cellMax_nonneg (fun z ↦ X ω s'' T (u j) z) (cc j) P
        refine max_le ?_ (add_nonneg (le_max_right _ _) h₈)
        rw [e₂]
        exact (hs ω x (u j) z).trans (add_le_add (le_max_left _ _)
          (le_cellMax (fun z ↦ X ω s'' T (u j) z) h₆))
      rw [h₄]
      refine (pow_le_pow_left₀ (le_max_right _ _) h₇ q).trans
        ((add_pow_le (le_max_right _ _) (cellMax_nonneg _ _ _) q).trans ?_)
      exact Finset.single_le_sum (f := fun j ↦ 2 ^ (q - 1) * (max (X ω s' n x (u j)) 0 ^ q +
          cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q))
        (fun j _ ↦ mul_nonneg (by positivity) (add_nonneg (pow_nonneg (le_max_right _ _) q)
          (pow_nonneg (cellMax_nonneg _ _ _) q))) hj
    have i₁ : ∀ j, Integrable (fun ω ↦ max (X ω s' n x (u j)) 0 ^ q) blockLaw := fun j ↦
      (hF.moments s' n x (u j)).max_zero.integrable_pow q
    have i₂ : ∀ j, Integrable (fun ω ↦ cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q)
        blockLaw := fun j ↦
      (hasMoments_cellMax (fun z ↦ hF.moments s'' T (u j) z) (cc j) P).integrable_pow q
    have i₃ : ∀ j, Integrable (fun ω ↦ 2 ^ (q - 1) * (max (X ω s' n x (u j)) 0 ^ q +
        cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q)) blockLaw := fun j ↦
      ((i₁ j).add (i₂ j)).const_mul _
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = R (L * T) ^ q := ⟨_, rfl⟩
    have hV₀ : 0 ≤ V := by
      rw [hV]
      exact pow_nonneg (hR₀ _ hLT).le q
    rw [← hV] at g₁ g₂ ⊢
    calc ∫ ω, cellMax (fun z ↦ X ω s (L * T) x z) c (L * P) ^ q ∂blockLaw
        ≤ ∫ ω, ∑ j ∈ Finset.Icc (-(L : ℤ)) L, 2 ^ (q - 1) * (max (X ω s' n x (u j)) 0 ^ q +
            cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q) ∂blockLaw :=
          integral_mono
            ((hasMoments_cellMax (fun z ↦ hF.moments s (L * T) x z) c _).integrable_pow q)
            (integrable_finsetSum _ fun j _ ↦ i₃ j) pw
      _ = ∑ j ∈ Finset.Icc (-(L : ℤ)) L, ∫ ω, 2 ^ (q - 1) * (max (X ω s' n x (u j)) 0 ^ q +
            cellMax (fun z ↦ X ω s'' T (u j) z) (cc j) P ^ q) ∂blockLaw :=
          integral_finsetSum _ fun j _ ↦ i₃ j
      _ ≤ ∑ _j ∈ Finset.Icc (-(L : ℤ)) L,
            2 ^ (q - 1) * (C * V + 2 * (K * C) * (θ ^ q * V)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [integral_const_mul, integral_add (i₁ j) (i₂ j)]
          exact mul_le_mul_of_nonneg_left (add_le_add (g₁ j hj) (g₂ j)) (by positivity)
      _ = K * C * V + 2 * (K * C) * V * (K * θ ^ q) := by
          have h₃ : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
          rw [Finset.sum_const, Int.card_Icc, h₃, nsmul_eq_mul, hK]
          ring
      _ ≤ 2 * (K * C) * V := by
          have h₃ := mul_le_mul_of_nonneg_left hθ
            (mul_nonneg (by linarith : 0 ≤ 2 * (K * C)) hV₀)
          linarith

/-! ### The two cases -/

variable {a b w lo hi β ε : ℝ} {g : ℝ → ℝ}

theorem Cone.fan_to (h : Cone a b w lo hi g) {r : ℕ} (hR : ∀ (m : ℕ) (y : ℤ), 1 ≤ m →
    Inner lo hi (y / m) → ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤
      C * R m ^ (2 * r + 2)) :
    Fan (fun ω s n x z ↦ excess a b w ω s n x z) ((lo + hi) / 2) (hi - lo) (2 * r + 2) C R where
  split s n n' := ⟨s, s + n, fun ω x y z ↦ excess_add_le h.a_pos.le h.b_pos.le w ω s n n' x y z⟩
  moments s n x z := hasMoments_excess h.a_pos.le h.b_pos.le w s n x z
  le s n x z hn hz := by
    have h₁ := ((identDistrib_excess a b w s n x z).comp
      (u := fun v ↦ max v 0 ^ (2 * r + 2))
      ((measurable_id.max measurable_const).pow_const _)).integral_eq
    refine h₁.le.trans (hR n (z - x) hn (inner_div (by exact_mod_cast hn) ?_))
    rwa [Int.cast_sub]

theorem Cone.fan_from (h : Cone a b w lo hi g) {r : ℕ} (hR : ∀ (m : ℕ) (y : ℤ), 1 ≤ m →
    Inner lo hi (y / m) → ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤
      C * R m ^ (2 * r + 2)) :
    Fan (fun ω s n x z ↦ excess a b w ω s n z x) (-((lo + hi) / 2)) (hi - lo) (2 * r + 2) C R where
  split s n n' := ⟨s + n', s, fun ω x y z ↦ by
    have h₁ := excess_add_le h.a_pos.le h.b_pos.le w ω s n' n z y x
    rw [Nat.add_comm n' n] at h₁
    exact h₁.trans (add_comm _ _).le⟩
  moments s n x z := hasMoments_excess h.a_pos.le h.b_pos.le w s n z x
  le s n x z hn hz := by
    have h₁ := ((identDistrib_excess a b w s n z x).comp
      (u := fun v ↦ max v 0 ^ (2 * r + 2))
      ((measurable_id.max measurable_const).pow_const _)).integral_eq
    refine h₁.le.trans (hR n (x - z) hn (inner_div (by exact_mod_cast hn) ?_))
    have h₂ : ((x - z : ℤ) : ℝ) - (lo + hi) / 2 * n = -((z : ℝ) - x - -((lo + hi) / 2) * n) := by
      rw [Int.cast_sub]
      ring
    rwa [h₂, abs_neg]

/-- **From a point to a cell and from a cell to a point.**  `L` and `B` may be taken as large as one
likes. -/
theorem Cone.exists_cell (h : Cone a b w lo hi g) (hβ : 0 < β - ε) {r : ℕ}
    (hr : 1 < ((2 * r + 2 : ℕ) : ℝ) * (β - ε)) (L₀ B₀ : ℕ) : ∃ (L B : ℕ) (C : ℝ), 4 ≤ L ∧ L₀ ≤ L ∧
      1 ≤ B ∧ B₀ ≤ B ∧ 32 ≤ (hi - lo) * B ∧ 0 ≤ C ∧
      ∀ R : ℕ → ℝ, Gauged a b w lo hi β ε R → ∀ (k s : ℕ) (x c : ℤ),
        (|(c : ℝ) - x - (lo + hi) / 2 * (B * L ^ k : ℕ)| ≤ (hi - lo) / 8 * (B * L ^ k : ℕ) →
          ∫ ω, cellMax (fun z ↦ excess a b w ω s (B * L ^ k) x z) c (L ^ k) ^ (2 * r + 2)
            ∂blockLaw ≤ C * R (B * L ^ k) ^ (2 * r + 2)) ∧
        (|(x : ℝ) - c - (lo + hi) / 2 * (B * L ^ k : ℕ)| ≤ (hi - lo) / 8 * (B * L ^ k : ℕ) →
          ∫ ω, cellMax (fun z ↦ excess a b w ω s (B * L ^ k) z x) c (L ^ k) ^ (2 * r + 2)
            ∂blockLaw ≤ C * R (B * L ^ k) ^ (2 * r + 2)) := by
  have hd : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  obtain ⟨C, hC, hup⟩ := h.exists_upper hβ hr
  obtain ⟨L, -, hL, hL₁⟩ := exists_pieces (3 * 2 ^ (2 * r + 2 - 1)) hr (max 4 L₀)
  obtain ⟨B, hB⟩ := exists_nat_ge (max (32 / (hi - lo)) (max 1 B₀))
  have hB₁ : 32 ≤ (hi - lo) * B := by
    have h₁ := (le_max_left _ _).trans hB
    rwa [div_le_iff₀ hd, mul_comm] at h₁
  have hB₂ : (1 : ℝ) ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hB₃ : (B₀ : ℝ) ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hL₂ : 4 ≤ L := (le_max_left _ _).trans hL
  have hL₃ : (4 : ℝ) ≤ L := by exact_mod_cast hL₂
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / L : ℝ) ^ (β - ε) := ⟨_, rfl⟩
  have hθ₀ : 0 ≤ θ := by
    rw [hθ]
    exact Real.rpow_nonneg (by positivity) _
  have hθ₁ : ((2 * L + 1 : ℕ) : ℝ) * 2 ^ (2 * r + 2 - 1) * θ ^ (2 * r + 2) ≤ 1 / 2 := by
    refine le_trans ?_ hL₁
    have h₁ : θ ≤ (2 / L : ℝ) ^ (β - ε) := by
      rw [hθ]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right one_le_two (by linarith)) hβ.le
    have h₂ := pow_le_pow_left₀ hθ₀ h₁ (2 * r + 2)
    have h₃ : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * L := by
      push_cast
      linarith
    have h₄ : (0 : ℝ) ≤ 2 ^ (2 * r + 2 - 1) := by positivity
    calc ((2 * L + 1 : ℕ) : ℝ) * 2 ^ (2 * r + 2 - 1) * θ ^ (2 * r + 2)
        ≤ 3 * L * 2 ^ (2 * r + 2 - 1) * ((2 / L : ℝ) ^ (β - ε)) ^ (2 * r + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h₃ h₄) h₂ (pow_nonneg hθ₀ _)
            (mul_nonneg (by linarith) h₄)
      _ = 3 * 2 ^ (2 * r + 2 - 1) * (L * ((2 / L : ℝ) ^ (β - ε)) ^ (2 * r + 2)) := by ring
  refine ⟨L, B, 2 * (((2 * L + 1 : ℕ) : ℝ) * 2 ^ (2 * r + 2 - 1) * C), hL₂,
    (le_max_right _ _).trans hL, by exact_mod_cast hB₂, by exact_mod_cast hB₃, hB₁, by positivity,
    fun R hR k s x c ↦ ?_⟩
  have hR₁ : ∀ n, 1 ≤ n → R n ≤ θ * R (L * n) := by
    intro n hn
    rw [hθ]
    refine hR.le_mul_rpow hβ.le hn (Nat.le_mul_of_pos_left n (by omega)) (le_of_eq ?_)
    rw [Nat.cast_mul, ← mul_assoc, one_div_mul_cancel (by linarith : (L : ℝ) ≠ 0), one_mul]
  constructor
  · exact (h.fan_to (hup R hR)).cell hL₂ hB₁ (fun n hn ↦ hR.pos hn)
      (fun n n' hn hn' ↦ hR.mono hβ.le hn hn') hR₁ hθ₁ hC k s x c
  · intro hc
    refine (h.fan_from (hup R hR)).cell hL₂ hB₁ (fun n hn ↦ hR.pos hn)
      (fun n n' hn hn' ↦ hR.mono hβ.le hn hn') hR₁ hθ₁ hC k s x c ?_
    have h₁ : (c : ℝ) - x - -((lo + hi) / 2) * (B * L ^ k : ℕ) =
        -((x : ℝ) - c - (lo + hi) / 2 * (B * L ^ k : ℕ)) := by ring
    rwa [h₁, abs_neg]

end KExclusionFlux.KExclusion.Price
