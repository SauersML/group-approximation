/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Hop
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The strong move as a mixture of words of rings

Up-rings and down-rings together do the same as flips: for each inner site, one of the two rings does
nothing and the other one is the flip, or both do nothing and the flip neither.  So
`flipGen m = ringMat m - 2 m`, and `strong m = exp (-2 m) * exp (ringMat m)` is a sum over all words of
rings with positive weights (`hasSum_strong`).

Hence, for two ordered paths, the difference of the values of the strong move is at least a constant
times the difference after any given short word (`strong_gap`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

variable {m : ℕ}

/-! ### Sums over all rings -/

/-- The sum of `φ` over the results of all rings. -/
def rings (φ : Steps m → ℝ) (s : Steps m) : ℝ :=
  ∑ r : Fin m × Bool, φ (hit r s)

theorem rings_iterate_succ (n : ℕ) (φ : Steps m → ℝ) (s : Steps m) :
    rings^[n + 1] φ s = ∑ r : Fin m × Bool, rings^[n] φ (hit r s) := by
  rw [Function.iterate_succ_apply']
  rfl

/-- `φ` belongs to the lower path and `ψ` to the higher path: the values of `φ` are at most those of
`ψ`, whenever the paths are ordered. -/
def Dominated (a : ℤ) (s : Steps m) (b : ℤ) (t : Steps m) (φ ψ : Steps m → ℝ) : Prop :=
  ∀ s' t', SameEnds s s' → SameEnds t t' → Below a s' b t' → φ s' ≤ ψ t'

theorem Dominated.after {a b : ℤ} {s t : Steps m} {φ ψ : Steps m → ℝ} (h : Dominated a s b t φ ψ)
    (r : Fin m × Bool) : Dominated a (hit r s) b (hit r t) φ ψ :=
  fun s' t' h1 h2 h3 ↦ h s' t' ((sameEnds_hit r s).trans h1) ((sameEnds_hit r t).trans h2) h3

theorem rings_iterate_le {a b : ℤ} {φ ψ : Steps m → ℝ} (n : ℕ) :
    ∀ {s t : Steps m}, Below a s b t → Dominated a s b t φ ψ → rings^[n] φ s ≤ rings^[n] ψ t := by
  induction n with
  | zero =>
    intro s t h1 h2
    exact h2 s t (SameEnds.refl s) (SameEnds.refl t) h1
  | succ n ih =>
    intro s t h1 h2
    rw [rings_iterate_succ, rings_iterate_succ]
    exact Finset.sum_le_sum fun r _ ↦ ih (below_hit h1 r) (h2.after r)

/-- One word is one of the terms. -/
theorem rings_iterate_gap {a b : ℤ} {φ ψ : Steps m → ℝ} (w : List (Fin m × Bool)) :
    ∀ {s t : Steps m}, Below a s b t → Dominated a s b t φ ψ →
      ψ (run w t) - φ (run w s) ≤ rings^[w.length] ψ t - rings^[w.length] φ s := by
  induction w with
  | nil =>
    intro s t _ _
    exact le_refl (ψ t - φ s)
  | cons r w ih =>
    intro s t h1 h2
    rw [List.length_cons, rings_iterate_succ, rings_iterate_succ, ← Finset.sum_sub_distrib,
      run_cons, run_cons]
    refine (ih (below_hit h1 r) (h2.after r)).trans ?_
    exact Finset.single_le_sum
      (f := fun r ↦ rings^[w.length] ψ (hit r t) - rings^[w.length] φ (hit r s))
      (fun r _ ↦ sub_nonneg.2 (rings_iterate_le w.length (below_hit h1 r) (h2.after r)))
      (mem_univ r)

theorem rings_iterate_const (n : ℕ) (c : ℝ) (s : Steps m) :
    rings^[n] (fun _ ↦ c) s = (2 * m : ℝ) ^ n * c := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [rings_iterate_succ, Finset.sum_congr rfl fun r _ ↦ ih (hit r s), Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      pow_succ]
    push_cast
    ring

/-! ### The matrix of the rings -/

/-- The matrix whose entry at `s, t` is the number of rings that take `s` to `t`. -/
def ringMat (m : ℕ) : Matrix (Steps m) (Steps m) ℝ :=
  Matrix.of fun s t ↦ ∑ r : Fin m × Bool, if hit r s = t then 1 else 0

theorem ringMat_mulVec (φ : Steps m → ℝ) : ringMat m *ᵥ φ = rings φ := by
  funext s
  change ∑ t, (∑ r : Fin m × Bool, if hit r s = t then (1 : ℝ) else 0) * φ t =
    ∑ r : Fin m × Bool, φ (hit r s)
  have h : ∀ t, (∑ r : Fin m × Bool, if hit r s = t then (1 : ℝ) else 0) * φ t =
      ∑ r : Fin m × Bool, if hit r s = t then φ t else 0 := by
    intro t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun t _ ↦ h t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_ite_eq, if_pos (mem_univ _)]

theorem ringMat_pow_mulVec (n : ℕ) (φ : Steps m → ℝ) : ringMat m ^ n *ᵥ φ = rings^[n] φ := by
  induction n with
  | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ringMat_mulVec, Function.iterate_succ_apply']

/-- One of the two rings at a site does nothing, and the other one does what the flip does. -/
theorem rise_add_fall (j : Fin m) (f : Steps m → ℝ) (s : Steps m) :
    f (rise j s) + f (fall j s) = f (flip j s) + f s := by
  by_cases h1 : s j.castSucc = false ∧ s j.succ = true
  · have e1 : rise j s = flip j s := if_pos h1
    have e2 : fall j s = s := if_neg fun h ↦ not_false_eq_true (h1.1.symm.trans h.1)
    rw [e1, e2]
  · have e1 : rise j s = s := if_neg h1
    by_cases h2 : s j.castSucc = true ∧ s j.succ = false
    · have e2 : fall j s = flip j s := if_pos h2
      rw [e1, e2, add_comm]
    · have e2 : fall j s = s := if_neg h2
      have h3 : s j.castSucc = s j.succ := by
        rcases inc_cases (s j.castSucc) with ⟨a, _⟩ | ⟨a, _⟩ <;>
          rcases inc_cases (s j.succ) with ⟨b, _⟩ | ⟨b, _⟩
        · rw [a, b]
        · exact absurd ⟨a, b⟩ h2
        · exact absurd ⟨a, b⟩ h1
        · rw [a, b]
      rw [e1, e2, flip_eq_self h3]

theorem flipGen_add (m : ℕ) :
    flipGen m + (2 * m : ℝ) • (1 : Matrix (Steps m) (Steps m) ℝ) = ringMat m := by
  ext s t
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  change ∑ j : Fin m, ((if flip j s = t then (1 : ℝ) else 0) - if s = t then 1 else 0) +
    2 * m * (if s = t then 1 else 0) = ∑ r : Fin m × Bool, if hit r s = t then (1 : ℝ) else 0
  have h1 : (2 * m * (if s = t then 1 else 0) : ℝ) =
      ∑ _j : Fin m, 2 * (if s = t then (1 : ℝ) else 0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (if rise j s = t then (1 : ℝ) else 0) + (if fall j s = t then 1 else 0) =
      (if flip j s = t then 1 else 0) + if s = t then 1 else 0 :=
    rise_add_fall j (fun u ↦ if u = t then (1 : ℝ) else 0) s
  rw [Fintype.sum_bool, hit_true, hit_false]
  linarith

/-! ### The exponential -/

/-- The exponential series of a matrix, applied to a vector. -/
theorem hasSum_exp_mulVec (A : Matrix (Steps m) (Steps m) ℝ) (φ : Steps m → ℝ) (s : Steps m) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (A ^ n *ᵥ φ) s) ((NormedSpace.exp A *ᵥ φ) s) := by
  letI : NormedRing (Matrix (Steps m) (Steps m) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Steps m) (Steps m) ℝ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix (Steps m) (Steps m) ℝ) := FiniteDimensional.complete ℝ _
  let entry : Matrix (Steps m) (Steps m) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M *ᵥ φ) s
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec]; rfl
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec]; rfl }
  have h := (LinearMap.toContinuousLinearMap entry).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have e : (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (A ^ n *ᵥ φ) s) =
      fun n : ℕ ↦ (LinearMap.toContinuousLinearMap entry) ((n.factorial : ℝ)⁻¹ • A ^ n) := by
    funext n
    change (n.factorial : ℝ)⁻¹ * (A ^ n *ᵥ φ) s = (((n.factorial : ℝ)⁻¹ • A ^ n) *ᵥ φ) s
    rw [Matrix.smul_mulVec]
    rfl
  rw [e]
  exact h

/-- The exponential series of a number. -/
theorem hasSum_exp_real (c : ℝ) : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * c ^ n) (Real.exp c) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c

theorem exp_smul_one_mulVec (c : ℝ) (φ : Steps m → ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Steps m) (Steps m) ℝ)) *ᵥ φ = Real.exp c • φ := by
  funext s
  refine (hasSum_exp_mulVec (c • (1 : Matrix (Steps m) (Steps m) ℝ)) φ s).unique ?_
  have e : (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ((c • (1 : Matrix (Steps m) (Steps m) ℝ)) ^ n *ᵥ φ) s) =
      fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * c ^ n * φ s := by
    funext n
    rw [smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [e, Pi.smul_apply, smul_eq_mul]
  exact (hasSum_exp_real c).mul_right (φ s)

/-- **The strong move is a mixture of words of rings**: the number of rings has the law of Poisson
with mean `2 m`, and given their number all words are equally likely. -/
theorem hasSum_strong (φ : Steps m → ℝ) (s : Steps m) :
    HasSum (fun n : ℕ ↦ Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] φ s))
      ((strong m *ᵥ φ) s) := by
  have h1 : flipGen m = (-(2 * m : ℝ)) • (1 : Matrix (Steps m) (Steps m) ℝ) + ringMat m := by
    rw [← flipGen_add, neg_smul]
    abel
  have h2 : Commute ((-(2 * m : ℝ)) • (1 : Matrix (Steps m) (Steps m) ℝ)) (ringMat m) :=
    (Commute.one_left (ringMat m)).smul_left _
  have h3 : strong m *ᵥ φ = Real.exp (-(2 * m)) • (NormedSpace.exp (ringMat m) *ᵥ φ) := by
    rw [strong, h1, Matrix.exp_add_of_commute _ _ h2, ← Matrix.mulVec_mulVec, exp_smul_one_mulVec]
  rw [h3, Pi.smul_apply, smul_eq_mul]
  have h4 := hasSum_exp_mulVec (ringMat m) φ s
  have e : (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (ringMat m ^ n *ᵥ φ) s) =
      fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * rings^[n] φ s := by
    funext n
    rw [ringMat_pow_mulVec]
  rw [e] at h4
  exact h4.mul_left _

/-! ### Order and the gap -/

/-- The constant that belongs to words of length at most `L`. -/
noncomputable def gapConst (m L : ℕ) : ℝ :=
  Real.exp (-(2 * m)) * (L.factorial : ℝ)⁻¹

theorem gapConst_pos (m L : ℕ) : 0 < gapConst m L :=
  mul_pos (Real.exp_pos _) (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos L)))

/-- The strong move keeps order. -/
theorem strong_mono {a b : ℤ} {s t : Steps m} {φ ψ : Steps m → ℝ} (h : Below a s b t)
    (hd : Dominated a s b t φ ψ) : (strong m *ᵥ φ) s ≤ (strong m *ᵥ ψ) t := by
  refine hasSum_le (fun n ↦ ?_) (hasSum_strong φ s) (hasSum_strong ψ t)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (rings_iterate_le n h hd)
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- **The gap.**  The strong move separates two ordered paths at least as much as a constant times any
short word of rings. -/
theorem strong_gap {L : ℕ} {a b : ℤ} {s t : Steps m} {φ ψ : Steps m → ℝ} (h : Below a s b t)
    (hd : Dominated a s b t φ ψ) {w : List (Fin m × Bool)} (hw : w.length ≤ L) :
    gapConst m L * (ψ (run w t) - φ (run w s)) ≤ (strong m *ᵥ ψ) t - (strong m *ᵥ φ) s := by
  have hs : HasSum (fun n : ℕ ↦ Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] ψ t) -
      Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] φ s))
      ((strong m *ᵥ ψ) t - (strong m *ᵥ φ) s) :=
    (hasSum_strong ψ t).sub (hasSum_strong φ s)
  have hterm : ∀ n : ℕ, Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] ψ t) -
      Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] φ s) =
      Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ * (rings^[n] ψ t - rings^[n] φ s) := fun n ↦ by ring
  have h0 : ∀ n : ℕ, 0 ≤ Real.exp (-(2 * m)) * (n.factorial : ℝ)⁻¹ :=
    fun n ↦ mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Nat.cast_nonneg _))
  have h1 : Real.exp (-(2 * m)) * (w.length.factorial : ℝ)⁻¹ *
      (rings^[w.length] ψ t - rings^[w.length] φ s) ≤ (strong m *ᵥ ψ) t - (strong m *ᵥ φ) s :=
    (hterm w.length).symm.trans_le (le_hasSum hs w.length fun n _ ↦
      (mul_nonneg (h0 n) (sub_nonneg.2 (rings_iterate_le n h hd))).trans_eq (hterm n).symm)
  refine le_trans ?_ h1
  have h2 := rings_iterate_gap w h hd
  have h3 : 0 ≤ ψ (run w t) - φ (run w s) := by
    refine sub_nonneg.2 (hd _ _ (sameEnds_run w s) (sameEnds_run w t) (below_run h w))
  have h4 : (L.factorial : ℝ)⁻¹ ≤ (w.length.factorial : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le hw))
  refine mul_le_mul ?_ h2 h3 (h0 _)
  exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

/-! ### The entries of the strong move -/

theorem strong_mulVec_const (c : ℝ) (s : Steps m) : (strong m *ᵥ fun _ ↦ c) s = c := by
  refine (hasSum_strong (fun _ ↦ c) s).unique ?_
  have e : (fun n : ℕ ↦ Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * rings^[n] (fun _ : Steps m ↦ c) s)) =
      fun n : ℕ ↦ Real.exp (-(2 * m)) * ((n.factorial : ℝ)⁻¹ * (2 * m : ℝ) ^ n) * c := by
    funext n
    rw [rings_iterate_const]
    ring
  have h := ((hasSum_exp_real (2 * m)).mul_left (Real.exp (-(2 * m)))).mul_right c
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  rw [e]
  exact h

theorem strong_row_sum (s : Steps m) : ∑ t, strong m s t = 1 := by
  have h := strong_mulVec_const (m := m) 1 s
  have e : (strong m *ᵥ fun _ ↦ (1 : ℝ)) s = ∑ t, strong m s t * 1 := rfl
  rw [e] at h
  simpa only [mul_one] using h

theorem strong_mulVec_single (s t : Steps m) :
    (strong m *ᵥ fun u ↦ if u = t then (1 : ℝ) else 0) s = strong m s t := by
  change ∑ u, strong m s u * (if u = t then (1 : ℝ) else 0) = strong m s t
  have h : ∀ u, strong m s u * (if u = t then (1 : ℝ) else 0) =
      if u = t then strong m s u else 0 := by
    intro u
    rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun u _ ↦ h u, Finset.sum_ite_eq' univ t fun u ↦ strong m s u,
    if_pos (mem_univ t)]

theorem dominated_single (s t : Steps m) :
    Dominated 0 s 0 s (fun _ ↦ (0 : ℝ)) fun u ↦ if u = t then (1 : ℝ) else 0 := by
  intro s' t' _ _ _
  change (0 : ℝ) ≤ if t' = t then 1 else 0
  by_cases h : t' = t
  · rw [if_pos h]
    exact zero_le_one
  · rw [if_neg h]

/-- Inside a class the entries are bounded below. -/
theorem gapConst_le_strong {L : ℕ} (hL : WordBound m L) {s t : Steps m} (h : SameEnds s t) :
    gapConst m L ≤ strong m s t := by
  obtain ⟨w, h1, h2⟩ := hL.connect h
  have h3 : gapConst m L * ((if run w s = t then (1 : ℝ) else 0) - 0) ≤
      (strong m *ᵥ fun u ↦ if u = t then (1 : ℝ) else 0) s - (strong m *ᵥ fun _ ↦ (0 : ℝ)) s :=
    strong_gap (Below.refl 0 s) (dominated_single s t) h1
  rw [strong_mulVec_single, strong_mulVec_const, if_pos h2, sub_zero, sub_zero, mul_one] at h3
  exact h3

/-- Outside of a class the entries vanish. -/
theorem strong_eq_zero {s t : Steps m} (h : ¬ SameEnds s t) : strong m s t = 0 := by
  refine le_antisymm ?_ ?_
  · have hd : Dominated 0 s 0 s (fun u ↦ if u = t then (1 : ℝ) else 0) fun _ ↦ (0 : ℝ) := by
      intro s' t' h2 _ _
      have h3 : ¬ s' = t := fun e ↦ h (by rw [← e]; exact h2)
      change (if s' = t then (1 : ℝ) else 0) ≤ 0
      rw [if_neg h3]
    have h1 : (strong m *ᵥ fun u ↦ if u = t then (1 : ℝ) else 0) s ≤
        (strong m *ᵥ fun _ ↦ (0 : ℝ)) s := strong_mono (Below.refl 0 s) hd
    rwa [strong_mulVec_single, strong_mulVec_const] at h1
  · have h1 : (strong m *ᵥ fun _ ↦ (0 : ℝ)) s ≤
        (strong m *ᵥ fun u ↦ if u = t then (1 : ℝ) else 0) s :=
      strong_mono (Below.refl 0 s) (dominated_single s t)
    rwa [strong_mulVec_single, strong_mulVec_const] at h1

theorem flipGen_transpose (m : ℕ) : (flipGen m)ᵀ = flipGen m := by
  ext s t
  change ∑ j : Fin m, ((if flip j t = s then (1 : ℝ) else 0) - if t = s then 1 else 0) =
    ∑ j : Fin m, ((if flip j s = t then (1 : ℝ) else 0) - if s = t then 1 else 0)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : flip j t = s ↔ flip j s = t := by
    constructor
    · intro h
      rw [← h, flip_flip]
    · intro h
      rw [← h, flip_flip]
  rw [if_congr h1 rfl rfl, if_congr (eq_comm (a := t) (b := s)) rfl rfl]

theorem strong_transpose (m : ℕ) : (strong m)ᵀ = strong m := by
  rw [strong, ← Matrix.exp_transpose, flipGen_transpose]

end FiniteRangeExclusion.Growth.Window
