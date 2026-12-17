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
* `gen`, `rho_injective`: let `U` be the matrix `(1 3; 0 1)` and `V` the matrix `(1 0; 3 1)`. The
  matrices `U ^ n * V * U ^ n` for `n = 0, 1, 2, ...` are free generators of a free group.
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

/-- A nonzero vector has a nonzero coordinate. -/
theorem coord_ne_zero (w : NonzeroVector) : w.1.1 ≠ 0 ∨ w.1.2 ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact w.2 (Prod.ext h.1 h.2)

theorem applyVec_matU (w : ℤ × ℤ) : applyVec matU w = (w.1 + 3 * w.2, w.2) := by
  simp [applyVec, matU]

theorem applyVec_matV (w : ℤ × ℤ) : applyVec matV w = (w.1, 3 * w.1 + w.2) := by
  simp [applyVec, matV]

theorem applyVec_matU_pow (n : ℕ) (w : ℤ × ℤ) :
    applyVec (matU ^ n) w = (w.1 + 3 * ((n : ℤ) * w.2), w.2) := by
  induction n with
  | zero => simp [applyVec_one]
  | succ n ih =>
    rw [pow_succ', applyVec_mul, ih, applyVec_matU]
    refine Prod.ext ?_ rfl
    change w.1 + 3 * ((n : ℤ) * w.2) + 3 * w.2 = w.1 + 3 * (((n + 1 : ℕ) : ℤ) * w.2)
    push_cast
    ring

/-- The matrices of the example, `U ^ n * V * U ^ n` for `n = 0, 1, 2, ...`, where `U` is
`(1 3; 0 1)` and `V` is `(1 0; 3 1)`. -/
def gen (n : ℕ) : SL2Z := matU ^ n * matV * matU ^ n

theorem gen_zero : gen 0 = matV := by
  unfold gen
  rw [pow_zero, one_mul, mul_one]

theorem gen_one : gen 1 = matU * matV * matU := by
  unfold gen
  rw [pow_one]

theorem applyVec_gen (n : ℕ) (w : ℤ × ℤ) : applyVec (gen n) w =
    (w.1 + 3 * ((n : ℤ) * w.2) + 3 * ((n : ℤ) * (3 * (w.1 + 3 * ((n : ℤ) * w.2)) + w.2)),
      3 * (w.1 + 3 * ((n : ℤ) * w.2)) + w.2) := by
  unfold gen
  simp only [applyVec_mul, applyVec_matU_pow, applyVec_matV]

/-! ### The ping-pong sets -/

/-- The condition for the ping-pong sets of the generators. The number `p` stands for `n * y`, so
`x - 3 * p` is the first coordinate of `U ^ (-n)` applied to `(x, y)`. -/
def InX (x y p : ℤ) : Prop :=
  (0 ≤ x - 3 * p ∧ x - 3 * p < y) ∨ (y < x - 3 * p ∧ x - 3 * p ≤ 0)

/-- The condition for the ping-pong sets of the inverses of the generators. The number `p` stands
for `n * y`, so `x + 3 * p` is the first coordinate of `U ^ n` applied to `(x, y)`. -/
def InY (x y p : ℤ) : Prop :=
  (x + 3 * p < 0 ∧ 0 < x + 3 * p + y) ∨ (0 < x + 3 * p ∧ x + 3 * p + y < 0)

/-- The ping-pong set for the generator with number `n`. -/
def setX (n : ℕ) : Set NonzeroVector := {w | InX w.1.1 w.1.2 ((n : ℤ) * w.1.2)}

/-- The ping-pong set for the inverse of the generator with number `n`. -/
def setY (n : ℕ) : Set NonzeroVector := {w | InY w.1.1 w.1.2 ((n : ℤ) * w.1.2)}

theorem mul_sign (n : ℕ) (y : ℤ) : (0 ≤ y ∧ 0 ≤ (n : ℤ) * y) ∨ (y ≤ 0 ∧ (n : ℤ) * y ≤ 0) := by
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  rcases le_total 0 y with h | h
  · exact Or.inl ⟨h, mul_nonneg hn h⟩
  · exact Or.inr ⟨h, mul_nonpos_of_nonneg_of_nonpos hn h⟩

theorem mul_step {n m : ℕ} (hnm : n < m) (y : ℤ) :
    (0 ≤ y ∧ (n : ℤ) * y + y ≤ (m : ℤ) * y) ∨ (y ≤ 0 ∧ (m : ℤ) * y ≤ (n : ℤ) * y + y) := by
  have h1 : (n : ℤ) + 1 ≤ m := by omega
  have e : ((n : ℤ) + 1) * y = (n : ℤ) * y + y := by rw [add_mul, one_mul]
  rw [← e]
  rcases le_total 0 y with h | h
  · exact Or.inl ⟨h, mul_le_mul_of_nonneg_right h1 h⟩
  · exact Or.inr ⟨h, mul_le_mul_of_nonpos_right h1 h⟩

theorem not_inX_inX {x y p q : ℤ} (h : (0 ≤ y ∧ p + y ≤ q) ∨ (y ≤ 0 ∧ q ≤ p + y))
    (h1 : InX x y p) (h2 : InX x y q) : False := by
  unfold InX at h1 h2
  omega

theorem not_inY_inY {x y p q : ℤ} (h : (0 ≤ y ∧ p + y ≤ q) ∨ (y ≤ 0 ∧ q ≤ p + y))
    (h1 : InY x y p) (h2 : InY x y q) : False := by
  unfold InY at h1 h2
  omega

theorem not_inX_inY {x y p q : ℤ} (hp : (0 ≤ y ∧ 0 ≤ p) ∨ (y ≤ 0 ∧ p ≤ 0))
    (hq : (0 ≤ y ∧ 0 ≤ q) ∨ (y ≤ 0 ∧ q ≤ 0)) (h1 : InX x y p) (h2 : InY x y q) : False := by
  unfold InX at h1
  unfold InY at h2
  omega

/-- The matrix `V` maps every vector outside of its second ping-pong set into its first one, written
in the coordinates that are moved by a power of `U`. -/
theorem inX_of_not_inY {x y p q : ℤ} (h0 : x ≠ 0 ∨ y ≠ 0) (hp : y ≠ 0 ∨ p = 0)
    (h : ¬InY x y p) : InX (x + 3 * p + 3 * q) (3 * (x + 3 * p) + y) q := by
  unfold InY at h
  unfold InX
  omega

/-- The homomorphism from the free group with the generators `0, 1, 2, ...` to `SL₂(ℤ)` that is
given by the matrices `gen n`. -/
def rho : FreeGroup ℕ →* SL2Z := FreeGroup.lift gen

theorem rho_of (n : ℕ) : rho (FreeGroup.of n) = gen n := FreeGroup.lift_apply_of

/-- **The matrices `gen n` are free generators of a free group.** -/
theorem rho_injective : Function.Injective rho := by
  let := vectorAction
  have hX : ∀ (n : ℕ) (w : NonzeroVector), w ∉ setY n → gen n • w ∈ setX n := by
    intro n w hw
    change InX (applyVec (gen n) w.1).1 (applyVec (gen n) w.1).2
      ((n : ℤ) * (applyVec (gen n) w.1).2)
    rw [applyVec_gen]
    have hp : w.1.2 ≠ 0 ∨ (n : ℤ) * w.1.2 = 0 := by
      by_cases h : w.1.2 = 0
      · exact Or.inr (by rw [h, mul_zero])
      · exact Or.inl h
    exact inX_of_not_inY (x := w.1.1) (y := w.1.2) (p := (n : ℤ) * w.1.2)
      (q := (n : ℤ) * (3 * (w.1.1 + 3 * ((n : ℤ) * w.1.2)) + w.1.2)) (coord_ne_zero w) hp hw
  have hXX : ∀ n m : ℕ, n < m → Disjoint (setX n) (setX m) := fun n m h =>
    Set.disjoint_left.mpr fun w h1 h2 => not_inX_inX (mul_step h w.1.2) h1 h2
  have hYY : ∀ n m : ℕ, n < m → Disjoint (setY n) (setY m) := fun n m h =>
    Set.disjoint_left.mpr fun w h1 h2 => not_inY_inY (mul_step h w.1.2) h1 h2
  refine FreeGroup.injective_lift_of_ping_pong gen setX setY (fun n => ?_)
    (fun n m h => (lt_or_gt_of_ne h).elim (hXX n m) fun h' => (hXX m n h').symm)
    (fun n m h => (lt_or_gt_of_ne h).elim (hYY n m) fun h' => (hYY m n h').symm)
    (fun n m => Set.disjoint_left.mpr fun w h1 h2 =>
      not_inX_inY (mul_sign n w.1.2) (mul_sign m w.1.2) h1 h2) (fun n => ?_) (fun n => ?_)
  · refine ⟨⟨(3 * (n : ℤ), 1), fun h => one_ne_zero (α := ℤ) (congrArg Prod.snd h)⟩, ?_⟩
    change InX (3 * (n : ℤ)) 1 ((n : ℤ) * 1)
    unfold InX
    omega
  · rintro _ ⟨w, hw, rfl⟩
    exact hX n w hw
  · rintro _ ⟨w, hw, rfl⟩
    by_contra h
    have h1 : gen n • (gen n)⁻¹ • w ∈ setX n := hX n _ h
    rw [smul_inv_smul] at h1
    exact hw h1

end JewettKriegerFreeGroups
