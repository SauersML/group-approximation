/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Law
public import FiniteRangeExclusion.Growth.Loops.Put
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.Abel

/-!
# An exclusion process with drift one is the corner growth process plus local balanced matrices

Let `p` be a jump law of finite range with drift `d > 0`.  The law `q = p / d + δ_{-1}` has mean zero.
So `q` is a combination of two-point laws, and each of these comes from a loop.  The jumps of the
exclusion process with law `q` are therefore, up to the choice of the starting place, jumps round
loops, and these fit into windows of a fixed size.  Taking away the loop `0, 1, 0`, that is, the jumps
by one in both directions, one arrives at the process with law `p / d` minus the process with
law `δ_1`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

section Linear

variable {N : ℕ} {E : Type*} [AddCommGroup E]

/-- A jump by zero is impossible. -/
theorem jump_zero (i : ZMod N) (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) : jump i 0 F h = 0 := by
  refine if_neg fun hQ ↦ ?_
  have h1 : h (i + 1) = h i - 1 := hQ.1
  have h2 : h (i + ((0 : ℤ) : ZMod N) + 1) = h (i + ((0 : ℤ) : ZMod N)) + 1 := hQ.2
  rw [Int.cast_zero, add_zero] at h2
  omega

variable [Module ℝ E]

/-- The generator is linear in the law. -/
theorem exclusion_eq [NeZero N] (q : ℤ →₀ ℝ) (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) :
    exclusion q F h = Finsupp.linearCombination ℝ (fun v ↦ ∑ i, jump i v F h) q := by
  rw [Finsupp.linearCombination_apply]
  unfold exclusion Finsupp.sum
  simp only [smul_sum]
  exact sum_comm

variable {n : ℕ}

theorem window_sub (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (x : ZMod N)
    (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) :
    window (A - B) x F h = window A x F h - window B x F h := by
  simp only [window, Matrix.sub_apply, sub_smul, sum_sub_distrib]

theorem window_smul (c : ℝ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) (x : ZMod N)
    (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) :
    window (c • A) x F h = c • window A x F h := by
  simp only [window, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]

theorem window_sum {ι : Type*} (S : Finset ι) (A : ι → Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (x : ZMod N) (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) :
    window (∑ i ∈ S, A i) x F h = ∑ i ∈ S, window (A i) x F h := by
  simp only [window, Matrix.sum_apply, sum_smul]
  exact sum_comm

end Linear

/-! ### The loops in a window -/

/-- The place `k` as a step of the window. -/
def place (m k : ℕ) : Fin (m + 1) :=
  ⟨k % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

theorem place_val {m k : ℕ} (hk : k < m + 1) : ((place m k : Fin (m + 1)) : ℕ) = k :=
  Nat.mod_eq_of_lt hk

/-- The jumps round the loop for `u` and `w`, as a matrix on the paths in a window. -/
noncomputable def loopMatrix (m u w : ℕ) : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℝ :=
  ∑ k ∈ range (loopLen u w), jumpMatrix (place m (loopPos u w k)) (place m (loopPos u w (k + 1)))

theorem loopMatrix_mem (m u w : ℕ) : loopMatrix m u w ∈ balanced (m + 1) :=
  loop_mem_balanced (fun k ↦ place m (loopPos u w k)) (loopLen u w)
    (by simp only [loopPos_loopLen, loopPos_zero])

/-- The sum of a loop over all windows is the exclusion process with the two-point law. -/
theorem sum_window_loopMatrix {N : ℕ} [NeZero N] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m u w : ℕ} (hm : m + 1 < N) (hu : 0 < u) (hw : 0 < w) (huw : u + w ≤ m + 1)
    (F : (ZMod N → ℤ) → E) {h : ZMod N → ℤ} (hh : IsHeight h) :
    ∑ x, window (loopMatrix m u w) x F h =
      ((w / u.gcd w : ℕ) : ℝ) • (∑ i, jump i (u : ℤ) F h) +
        ((u / u.gcd w : ℕ) : ℝ) • ∑ i, jump i (-(w : ℤ)) F h := by
  have hp : ∀ k, ((place m (loopPos u w k) : Fin (m + 1)) : ℕ) = loopPos u w k :=
    fun k ↦ place_val ((loopPos_lt hu k).trans_le huw)
  have h1 : ∀ k, ∑ x : ZMod N,
      window (jumpMatrix (place m (loopPos u w k)) (place m (loopPos u w (k + 1)))) x F h =
      ∑ i, jump i ((loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ)) F h := by
    intro k
    refine Fintype.sum_equiv (Equiv.addRight ((loopPos u w k : ℕ) : ZMod N)) _ _ fun x ↦ ?_
    have h2 := window_jumpMatrix hh hm x (place m (loopPos u w k)) (place m (loopPos u w (k + 1))) F
    rw [hp, hp] at h2
    exact h2
  have h2 : ∑ x, window (loopMatrix m u w) x F h =
      ∑ k ∈ range (loopLen u w),
        ∑ i, jump i ((loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ)) F h := by
    simp only [loopMatrix, window_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ h1 k
  rw [h2, sum_loop hu hw fun v ↦ ∑ i, jump i v F h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-! ### The window form -/

/-- `WindowForm`, for functions with values in any real vector space. -/
theorem exists_window (p : ℤ →₀ ℝ) (hp : ∀ v, 0 ≤ p v) (hd : 0 < drift p) :
    ∃ (m : ℕ) (W : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℝ), W ∈ balanced (m + 1) ∧
      ∀ (N : ℕ) [NeZero N], m + 1 < N → ∀ (E : Type) [AddCommGroup E] [Module ℝ E]
        (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ), IsHeight h →
        exclusion ((drift p)⁻¹ • p) F h =
          exclusion (Finsupp.single 1 1) F h + ∑ x, window W x F h := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ →₀ ℝ, q = (drift p)⁻¹ • p + Finsupp.single (-1) 1 := ⟨_, rfl⟩
  have hq0 : ∀ v, 0 ≤ q v := by
    intro v
    rw [hq, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    refine add_nonneg (mul_nonneg (inv_nonneg.2 hd.le) (hp v)) ?_
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hqm : drift q = 0 := by
    rw [hq, drift_eq, map_add, map_smul, ← drift_eq, Finsupp.linearCombination_single, smul_eq_mul,
      inv_mul_cancel₀ hd.ne', one_smul]
    norm_num
  obtain ⟨r, c, -, hc⟩ := twoPointLaws q hq0 hqm
  refine ⟨2 * r + 1, ∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r, c u w • loopMatrix (2 * r + 1) u w -
    loopMatrix (2 * r + 1) 1 1, ?_, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun w _ ↦ ?_)
      (loopMatrix_mem _ 1 1)
    exact Submodule.smul_mem _ _ (loopMatrix_mem _ u w)
  · intro N _ hN E _ _ F h hh
    have e1 : exclusion q F h = exclusion ((drift p)⁻¹ • p) F h + ∑ i, jump i (-1) F h := by
      rw [exclusion_eq q, hq, map_add, ← exclusion_eq, Finsupp.linearCombination_single, one_smul]
    have e2 : exclusion q F h = ∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r,
        c u w • ∑ x, window (loopMatrix (2 * r + 1) u w) x F h := by
      rw [exclusion_eq, sum_smul_twoPoint hc]
      have z : ∑ i, jump i 0 F h = 0 := sum_eq_zero fun i _ ↦ jump_zero i F h
      rw [z, smul_zero, zero_add]
      refine sum_congr rfl fun u hu ↦ sum_congr rfl fun w hw ↦ ?_
      have hu' := mem_Icc.1 hu
      have hw' := mem_Icc.1 hw
      rw [sum_window_loopMatrix hN (by omega) (by omega) (by omega) F hh]
    have e3 : ∑ x, window (loopMatrix (2 * r + 1) 1 1) x F h =
        ∑ i, jump i 1 F h + ∑ i, jump i (-1) F h := by
      rw [sum_window_loopMatrix hN Nat.one_pos Nat.one_pos (by omega) F hh, Nat.gcd_self,
        Nat.div_self Nat.one_pos, Nat.cast_one, one_smul, one_smul, Nat.cast_one]
    have e4 : exclusion (Finsupp.single 1 1) F h = ∑ i, jump i 1 F h := by
      rw [exclusion_eq, Finsupp.linearCombination_single, one_smul]
    have e5 : ∑ x, window (∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r, c u w • loopMatrix (2 * r + 1) u w -
        loopMatrix (2 * r + 1) 1 1) x F h =
        ∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r, c u w • ∑ x, window (loopMatrix (2 * r + 1) u w) x F h -
          ∑ x, window (loopMatrix (2 * r + 1) 1 1) x F h := by
      simp only [window_sub, window_sum, window_smul, sum_sub_distrib, smul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl fun u _ ↦ sum_comm
    rw [e5, ← e2, e1, e3, e4]
    abel

theorem windowForm : Statement.WindowForm := by
  intro p hp hd
  obtain ⟨m, W, ⟨h1, h2, h3⟩, h4⟩ := exists_window p hp hd
  refine ⟨m, W, fun s s' h ↦ ?_, h2, h3, fun N _ hN F h hh ↦ h4 N hN ℂ F h hh⟩
  by_contra hne
  exact h (h1 s s' hne)

end FiniteRangeExclusion.Growth.Loops
