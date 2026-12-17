/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Ping-pong with integer vectors

This file contains the combinatorial part of the example, without measures.

* `tsum_le_of_pingPong`: two permutations `u`, `v` of a set play ping-pong on two subsets that
  cover the support of a square summable function `c`. Then `c` cannot be almost invariant under
  both: `∑ |c|² ≤ 32 (∑ |c ∘ u - c|² + ∑ |c ∘ v - c|²)`.
* `eq_zero_of_invariant`: a square summable function that is invariant under a permutation
  vanishes at every point with an infinite orbit, here at points where a convex function along the
  orbit is positive.
* `rho`, `rho_injective`: the matrices `(10 3; 3 1)` and `(1 0; 3 1)` in `SL₂(ℤ)` are free
  generators of a free group.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace JewettKriegerFreeGroups

universe u

/-! ### Two permutations that play ping-pong -/

section Counting

variable {I : Type u}

/-- If `a` and `b` are close, then their squares are close. -/
theorem sq_norm_ge (a b : ℂ) :
    ‖b‖ ^ 2 - 8 * ‖a - b‖ ^ 2 - (‖a‖ ^ 2 + ‖b‖ ^ 2) / 16 ≤ ‖a‖ ^ 2 := by
  have h0 : ‖b‖ - ‖a‖ ≤ ‖a - b‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le b a
  have h1 : (‖b‖ - ‖a‖) * (‖b‖ + ‖a‖) ≤ ‖a - b‖ * (‖b‖ + ‖a‖) :=
    mul_le_mul_of_nonneg_right h0 (add_nonneg (norm_nonneg b) (norm_nonneg a))
  nlinarith [h1, sq_nonneg (16 * ‖a - b‖ - (‖b‖ + ‖a‖)), sq_nonneg (‖b‖ - ‖a‖)]

/-- The difference of a square summable function and its translate is square summable. -/
theorem summable_sq_sub {c d : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2)
    (hd : Summable fun i => ‖d i‖ ^ 2) : Summable fun i => ‖c i - d i‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) ((hc.add hd).mul_left 2)
  have h : ‖c i - d i‖ ≤ ‖c i‖ + ‖d i‖ := norm_sub_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h2, sq_nonneg (‖c i‖ - ‖d i‖)]

/-- A square summable function stays square summable after a permutation. -/
theorem summable_sq_comp {c : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2) (g : Equiv.Perm I) :
    Summable fun i => ‖c (g i)‖ ^ 2 :=
  hc.comp_injective g.injective

/-- The mass of `P` changes little under a permutation that almost fixes `c`. -/
theorem mass_ge {c : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2) (g : Equiv.Perm I) (P : Set I) :
    ∑' i, P.indicator (fun i => ‖c i‖ ^ 2) i - 8 * ∑' i, ‖c (g i) - c i‖ ^ 2
      - (∑' i, ‖c i‖ ^ 2 + ∑' i, ‖c i‖ ^ 2) / 16
      ≤ ∑' i, P.indicator (fun i => ‖c (g i)‖ ^ 2) i := by
  have hg := summable_sq_comp hc g
  have h1 : HasSum (fun i => ‖c (g i)‖ ^ 2) (∑' i, ‖c i‖ ^ 2) :=
    (Equiv.hasSum_iff g (f := fun i => ‖c i‖ ^ 2)).mpr hc.hasSum
  have h2 := (((hc.indicator P).hasSum.sub ((summable_sq_sub hg hc).hasSum.mul_left 8)).sub
    ((h1.add hc.hasSum).div_const 16))
  refine hasSum_le (fun i => ?_) h2 (hg.indicator P).hasSum
  by_cases hi : i ∈ P
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
    exact sq_norm_ge (c (g i)) (c i)
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
    have h3 := sq_nonneg ‖c (g i) - c i‖
    have h4 := sq_nonneg ‖c (g i)‖
    have h5 := sq_nonneg ‖c i‖
    linarith

/-- If `u` and `v` map `P` onto disjoint subsets of `P`, then the mass of `P` is small. -/
theorem mass_le {c : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2) (u v : Equiv.Perm I) (P : Set I)
    (hu : ∀ i ∈ P, u i ∈ P) (hv : ∀ i ∈ P, v i ∈ P) (hd : ∀ i ∈ P, ∀ j ∈ P, u i ≠ v j) :
    ∑' i, P.indicator (fun i => ‖c i‖ ^ 2) i ≤
      8 * (∑' i, ‖c (u i) - c i‖ ^ 2 + ∑' i, ‖c (v i) - c i‖ ^ 2) + (∑' i, ‖c i‖ ^ 2) / 4 := by
  have hsum : ∀ g : Equiv.Perm I,
      HasSum (fun j => P.indicator (fun i => ‖c (g i)‖ ^ 2) (g.symm j))
        (∑' i, P.indicator (fun i => ‖c (g i)‖ ^ 2) i) := fun g =>
    (Equiv.hasSum_iff g.symm (f := P.indicator fun i => ‖c (g i)‖ ^ 2)).mpr
      ((summable_sq_comp hc g).indicator P).hasSum
  have key : ∑' i, P.indicator (fun i => ‖c (u i)‖ ^ 2) i
      + ∑' i, P.indicator (fun i => ‖c (v i)‖ ^ 2) i
      ≤ ∑' i, P.indicator (fun i => ‖c i‖ ^ 2) i := by
    refine hasSum_le (fun j => ?_) ((hsum u).add (hsum v)) (hc.indicator P).hasSum
    by_cases h1 : u.symm j ∈ P
    · have hj : j ∈ P := by simpa using hu _ h1
      have h2 : v.symm j ∉ P := fun h2 => hd _ h1 _ h2 (by simp)
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hj]
      simp
    · by_cases h2 : v.symm j ∈ P
      · have hj : j ∈ P := by simpa using hv _ h2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hj]
        simp
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) j
  have h1 := mass_ge hc u P
  have h2 := mass_ge hc v P
  linarith

/-- The mean square change is the same for a permutation and its inverse. -/
theorem tsum_sub_symm (c : I → ℂ) (g : Equiv.Perm I) :
    ∑' i, ‖c (g.symm i) - c i‖ ^ 2 = ∑' i, ‖c (g i) - c i‖ ^ 2 := by
  rw [← Equiv.tsum_eq g fun i => ‖c (g.symm i) - c i‖ ^ 2]
  refine tsum_congr fun _ => ?_
  rw [Equiv.symm_apply_apply, norm_sub_rev]

/-- **Ping-pong gives a gap.** Let `u` and `v` map `P` onto disjoint subsets of `P`, and let
their inverses map `Q` onto disjoint subsets of `Q`. If `c` is square summable and vanishes
outside of `P ∪ Q`, then `∑ |c|² ≤ 32 (∑ |c ∘ u - c|² + ∑ |c ∘ v - c|²)`. -/
theorem tsum_le_of_pingPong {c : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2) (u v : Equiv.Perm I)
    (P Q : Set I) (hcov : ∀ i, c i ≠ 0 → i ∈ P ∨ i ∈ Q)
    (hPu : ∀ i ∈ P, u i ∈ P) (hPv : ∀ i ∈ P, v i ∈ P) (hP : ∀ i ∈ P, ∀ j ∈ P, u i ≠ v j)
    (hQu : ∀ i ∈ Q, u.symm i ∈ Q) (hQv : ∀ i ∈ Q, v.symm i ∈ Q)
    (hQ : ∀ i ∈ Q, ∀ j ∈ Q, u.symm i ≠ v.symm j) :
    ∑' i, ‖c i‖ ^ 2 ≤ 32 * (∑' i, ‖c (u i) - c i‖ ^ 2 + ∑' i, ‖c (v i) - c i‖ ^ 2) := by
  have h1 := mass_le hc u v P hPu hPv hP
  have h2 := mass_le hc u.symm v.symm Q hQu hQv hQ
  rw [tsum_sub_symm c u, tsum_sub_symm c v] at h2
  have h3 : ∑' i, ‖c i‖ ^ 2 ≤ ∑' i, P.indicator (fun i => ‖c i‖ ^ 2) i
      + ∑' i, Q.indicator (fun i => ‖c i‖ ^ 2) i := by
    refine hasSum_le (fun i => ?_) hc.hasSum
      ((hc.indicator P).hasSum.add (hc.indicator Q).hasSum)
    have hPn := Set.indicator_nonneg (s := P) (f := fun i => ‖c i‖ ^ 2) (fun _ _ => sq_nonneg _) i
    have hQn := Set.indicator_nonneg (s := Q) (f := fun i => ‖c i‖ ^ 2) (fun _ _ => sq_nonneg _) i
    by_cases h0 : c i = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg hPn hQn
    · rcases hcov i h0 with h | h
      · rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_right hQn
      · rw [Set.indicator_of_mem (s := Q) h]
        exact le_add_of_nonneg_left hPn
  linarith

/-! ### Invariant functions vanish on infinite orbits -/

/-- One direction of `eq_zero_of_invariant`: the function `e` does not decrease at the first
step. -/
theorem eq_zero_of_invariant_aux {c : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2)
    (A : Equiv.Perm I) (hA : ∀ i, c (A i) = c i) (e : I → ℤ)
    (he : ∀ i, 3 * e i ≤ e (A i) + e (A.symm i)) {i : I} (hi : 0 < e i) (h1 : e i ≤ e (A i)) :
    c i = 0 := by
  have hconv : ∀ k : ℕ, 3 * e (A^[k + 1] i) ≤ e (A^[k + 1 + 1] i) + e (A^[k] i) := by
    intro k
    have h2 := he (A^[k + 1] i)
    have e1 : A (A^[k + 1] i) = A^[k + 1 + 1] i := (Function.iterate_succ_apply' A (k + 1) i).symm
    have e2 : A.symm (A^[k + 1] i) = A^[k] i := by
      rw [Function.iterate_succ_apply' A k i, Equiv.symm_apply_apply]
    rw [e1, e2] at h2
    exact h2
  have hs : ∀ k : ℕ, 0 < e (A^[k] i) ∧ e (A^[k] i) ≤ e (A^[k + 1] i) := by
    intro k
    induction k with
    | zero => exact ⟨hi, h1⟩
    | succ k ih =>
      have h2 := hconv k
      have h3 := ih.1
      have h4 := ih.2
      exact ⟨by linarith, by linarith⟩
  have hmono : StrictMono fun k : ℕ => e (A^[k + 1] i) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change e (A^[k + 1] i) < e (A^[k + 1 + 1] i)
    have h2 := hconv k
    have h3 := (hs k).2
    have h4 := (hs (k + 1)).1
    linarith
  have hinj : Function.Injective fun k : ℕ => A^[k + 1] i := fun _ _ hkl =>
    hmono.injective (congrArg e hkl)
  have hconst : ∀ k : ℕ, c (A^[k] i) = c i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hA, ih]
  have hsum : Summable fun k : ℕ => ‖c (A^[k + 1] i)‖ ^ 2 := hc.comp_injective hinj
  simp only [hconst] at hsum
  have h5 := (summable_const_iff _).mp hsum
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)

/-- Let the square summable function `c` be invariant under the permutation `A`, and let `e` be
an integer function that is strictly convex along the orbits where it is positive. Then `c`
vanishes at every point where `e` is positive. -/
theorem eq_zero_of_invariant {c : I → ℂ} (hc : Summable fun i => ‖c i‖ ^ 2) (A : Equiv.Perm I)
    (hA : ∀ i, c (A i) = c i) (e : I → ℤ) (he : ∀ i, 3 * e i ≤ e (A i) + e (A.symm i)) {i : I}
    (hi : 0 < e i) : c i = 0 := by
  by_cases h1 : e i ≤ e (A i)
  · exact eq_zero_of_invariant_aux hc A hA e he hi h1
  · refine eq_zero_of_invariant_aux hc A.symm (fun j => ?_) e (fun j => ?_) hi ?_
    · rw [← hA (A.symm j), Equiv.apply_symm_apply]
    · rw [Equiv.symm_symm, add_comm]
      exact he j
    · have h2 := he i
      rw [not_le] at h1
      linarith

end Counting

/-! ### Free generators in `SL₂(ℤ)` -/

/-- The group `SL₂(ℤ)`. -/
abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The matrix `(1 3; 0 1)`. -/
def matU : SL2Z := ⟨!![1, 3; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The matrix `(1 0; 3 1)`. -/
def matV : SL2Z := ⟨!![1, 0; 3, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The nonzero vectors in `ℤ²`. -/
abbrev NonzeroVector := {w : ℤ × ℤ // w ≠ 0}

/-- A matrix applied to a vector. -/
def applyVec (M : SL2Z) (w : ℤ × ℤ) : ℤ × ℤ :=
  (M.1 0 0 * w.1 + M.1 0 1 * w.2, M.1 1 0 * w.1 + M.1 1 1 * w.2)

theorem applyVec_one (w : ℤ × ℤ) : applyVec 1 w = w := by
  simp [applyVec]

theorem applyVec_mul (M N : SL2Z) (w : ℤ × ℤ) : applyVec (M * N) w = applyVec M (applyVec N w) := by
  ext
  · simp only [applyVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp only [applyVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem applyVec_ne_zero (M : SL2Z) {w : ℤ × ℤ} (hw : w ≠ 0) : applyVec M w ≠ 0 := by
  intro h
  apply hw
  rw [← applyVec_one w, ← inv_mul_cancel M, applyVec_mul, h]
  simp [applyVec]

/-- `SL₂(ℤ)` acts on the nonzero vectors. -/
@[reducible] def vectorAction : MulAction SL2Z NonzeroVector where
  smul M w := ⟨applyVec M w.1, applyVec_ne_zero M w.2⟩
  one_smul w := Subtype.ext (applyVec_one w.1)
  mul_smul M N w := Subtype.ext (applyVec_mul M N w.1)

/-- The ping-pong sets for the generators: vectors near the attracting direction of the generator
number `i`. For `i = 0` these are the vectors `(x, y)` with `|y| < |x|` and `0 ≤ x y`. -/
def setX (i : Fin 2) : Set NonzeroVector :=
  if i = 0 then {w | (0 ≤ w.1.2 ∧ w.1.2 < w.1.1) ∨ (w.1.1 < w.1.2 ∧ w.1.2 ≤ 0)}
  else {w | (0 ≤ w.1.1 ∧ w.1.1 < w.1.2) ∨ (w.1.2 < w.1.1 ∧ w.1.1 ≤ 0)}

/-- The ping-pong sets for the inverses of the generators. For `i = 0` these are the vectors
`(x, y)` with `|y| < |x|` and `x y < 0`. -/
def setY (i : Fin 2) : Set NonzeroVector :=
  if i = 0 then {w | (w.1.2 < 0 ∧ 0 < w.1.1 + w.1.2) ∨ (0 < w.1.2 ∧ w.1.1 + w.1.2 < 0)}
  else {w | (w.1.1 < 0 ∧ 0 < w.1.1 + w.1.2) ∨ (0 < w.1.1 ∧ w.1.1 + w.1.2 < 0)}

theorem mem_setX_zero (w : NonzeroVector) : w ∈ setX 0 ↔
    (0 ≤ w.1.2 ∧ w.1.2 < w.1.1) ∨ (w.1.1 < w.1.2 ∧ w.1.2 ≤ 0) := by
  unfold setX
  rw [if_pos rfl]
  exact Iff.rfl

theorem mem_setX_one (w : NonzeroVector) : w ∈ setX 1 ↔
    (0 ≤ w.1.1 ∧ w.1.1 < w.1.2) ∨ (w.1.2 < w.1.1 ∧ w.1.1 ≤ 0) := by
  unfold setX
  rw [if_neg one_ne_zero]
  exact Iff.rfl

theorem mem_setY_zero (w : NonzeroVector) : w ∈ setY 0 ↔
    (w.1.2 < 0 ∧ 0 < w.1.1 + w.1.2) ∨ (0 < w.1.2 ∧ w.1.1 + w.1.2 < 0) := by
  unfold setY
  rw [if_pos rfl]
  exact Iff.rfl

theorem mem_setY_one (w : NonzeroVector) : w ∈ setY 1 ↔
    (w.1.1 < 0 ∧ 0 < w.1.1 + w.1.2) ∨ (0 < w.1.1 ∧ w.1.1 + w.1.2 < 0) := by
  unfold setY
  rw [if_neg one_ne_zero]
  exact Iff.rfl

/-- A nonzero vector has a nonzero coordinate. -/
theorem coord_ne_zero (w : NonzeroVector) : w.1.1 ≠ 0 ∨ w.1.2 ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact w.2 (Prod.ext h.1 h.2)

theorem applyVec_matU (w : ℤ × ℤ) : applyVec matU w = (w.1 + 3 * w.2, w.2) := by
  simp [applyVec, matU]

theorem applyVec_matV (w : ℤ × ℤ) : applyVec matV w = (w.1, 3 * w.1 + w.2) := by
  simp [applyVec, matV]

theorem applyVec_matU_inv (w : ℤ × ℤ) : applyVec matU⁻¹ w = (w.1 - 3 * w.2, w.2) := by
  have h : applyVec matU (w.1 - 3 * w.2, w.2) = w := by
    rw [applyVec_matU]
    exact Prod.ext (by simp) rfl
  calc applyVec matU⁻¹ w = applyVec matU⁻¹ (applyVec matU (w.1 - 3 * w.2, w.2)) := by rw [h]
    _ = (w.1 - 3 * w.2, w.2) := by rw [← applyVec_mul, inv_mul_cancel, applyVec_one]

theorem applyVec_matV_inv (w : ℤ × ℤ) : applyVec matV⁻¹ w = (w.1, w.2 - 3 * w.1) := by
  have h : applyVec matV (w.1, w.2 - 3 * w.1) = w := by
    rw [applyVec_matV]
    exact Prod.ext rfl (by simp)
  calc applyVec matV⁻¹ w = applyVec matV⁻¹ (applyVec matV (w.1, w.2 - 3 * w.1)) := by rw [h]
    _ = (w.1, w.2 - 3 * w.1) := by rw [← applyVec_mul, inv_mul_cancel, applyVec_one]

/-- A relation on `Fin 2` that holds for `(0, 1)` and `(1, 0)` holds for all distinct pairs. -/
theorem pairwise_fin_two {r : Fin 2 → Fin 2 → Prop} (h01 : r 0 1) (h10 : r 1 0) : Pairwise r := by
  have h : ∀ i j : Fin 2, i ≠ j → r i j := Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => h01⟩,
      Fin.forall_fin_two.mpr ⟨fun _ => h10, fun h => absurd rfl h⟩⟩
  exact fun i j => h i j

/-- `(1 3; 0 1)` and `(1 0; 3 1)` are free generators of a free group. -/
theorem lift_matU_matV_injective :
    Function.Injective (FreeGroup.lift (![matU, matV] : Fin 2 → SL2Z)) := by
  letI := vectorAction
  have incl : ∀ (M : SL2Z) (S R : Set NonzeroVector),
      (∀ w, w ∉ S → ∀ w' : NonzeroVector, w'.1 = applyVec M w.1 → w' ∈ R) → M • Sᶜ ⊆ R := by
    intro M S R h
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw _ rfl
  have hXX : Disjoint (setX 0) (setX 1) := Set.disjoint_left.mpr fun _ h0 h1 => by
    rw [mem_setX_zero] at h0
    rw [mem_setX_one] at h1
    omega
  have hYY : Disjoint (setY 0) (setY 1) := Set.disjoint_left.mpr fun _ h0 h1 => by
    rw [mem_setY_zero] at h0
    rw [mem_setY_one] at h1
    omega
  refine FreeGroup.injective_lift_of_ping_pong (![matU, matV] : Fin 2 → SL2Z) setX setY
    (Fin.forall_fin_two.mpr ⟨⟨⟨(1, 0), by decide⟩, ?_⟩, ⟨⟨(0, 1), by decide⟩, ?_⟩⟩)
    (pairwise_fin_two hXX hXX.symm) (pairwise_fin_two hYY hYY.symm)
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    (Fin.forall_fin_two.mpr ⟨incl matU _ _ ?_, incl matV _ _ ?_⟩)
    (Fin.forall_fin_two.mpr ⟨incl matU⁻¹ _ _ ?_, incl matV⁻¹ _ _ ?_⟩)
  · exact (mem_setX_zero _).mpr (Or.inl ⟨le_refl (0 : ℤ), zero_lt_one' ℤ⟩)
  · exact (mem_setX_one _).mpr (Or.inl ⟨le_refl (0 : ℤ), zero_lt_one' ℤ⟩)
  · refine Set.disjoint_left.mpr fun w h0 h1 => ?_
    rw [mem_setX_zero] at h0
    rw [mem_setY_zero] at h1
    omega
  · refine Set.disjoint_left.mpr fun w h0 h1 => ?_
    rw [mem_setX_zero] at h0
    rw [mem_setY_one] at h1
    omega
  · refine Set.disjoint_left.mpr fun w h0 h1 => ?_
    rw [mem_setX_one] at h0
    rw [mem_setY_zero] at h1
    omega
  · refine Set.disjoint_left.mpr fun w h0 h1 => ?_
    rw [mem_setX_one] at h0
    rw [mem_setY_one] at h1
    omega
  · intro w hw w' h
    have h0 := coord_ne_zero w
    rw [applyVec_matU] at h
    rw [mem_setY_zero] at hw
    rw [mem_setX_zero, h]
    dsimp only
    omega
  · intro w hw w' h
    have h0 := coord_ne_zero w
    rw [applyVec_matV] at h
    rw [mem_setY_one] at hw
    rw [mem_setX_one, h]
    dsimp only
    omega
  · intro w hw w' h
    have h0 := coord_ne_zero w
    rw [applyVec_matU_inv] at h
    rw [mem_setX_zero] at hw
    rw [mem_setY_zero, h]
    dsimp only
    omega
  · intro w hw w' h
    have h0 := coord_ne_zero w
    rw [applyVec_matV_inv] at h
    rw [mem_setX_one] at hw
    rw [mem_setY_one, h]
    dsimp only
    omega

/-- The two matrices of the example: `(10 3; 3 1)` for the first generator of the free group and
`(1 0; 3 1)` for the second one. -/
def gen : Fin 2 → SL2Z := ![matU * matV, matV]

/-- The homomorphism from the free group on two generators to `SL₂(ℤ)` that is given by the two
matrices. -/
def rho : FreeGroup (Fin 2) →* SL2Z := FreeGroup.lift gen

theorem rho_of (i : Fin 2) : rho (FreeGroup.of i) = gen i := FreeGroup.lift_apply_of

/-- The two matrices are free generators of a free group. -/
theorem rho_injective : Function.Injective rho := by
  let θ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 1]
  let κ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![FreeGroup.of 0 * (FreeGroup.of 1)⁻¹, FreeGroup.of 1]
  have h1 : κ.comp θ = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ (Fin.forall_fin_two.mpr ⟨by simp [θ, κ], by simp [θ, κ]⟩)
  have h2 : rho = (FreeGroup.lift (![matU, matV] : Fin 2 → SL2Z)).comp θ :=
    FreeGroup.ext_hom _ _ (Fin.forall_fin_two.mpr ⟨by simp [rho, gen, θ], by simp [rho, gen, θ]⟩)
  have h3 : Function.Injective θ := fun x y hxy => by
    have h4 : (κ.comp θ) x = (κ.comp θ) y := congrArg κ hxy
    rw [h1] at h4
    exact h4
  rw [h2, MonoidHom.coe_comp]
  exact lift_matU_matV_injective.comp h3

end JewettKriegerFreeGroups
