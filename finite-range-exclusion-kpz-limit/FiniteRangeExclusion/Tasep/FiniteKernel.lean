/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Sasamoto
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The determinant of Sasamoto's identity as `det (1 - K)`

This is the formula of Borodin, Ferrari, Prähofer and Sasamoto. It needs no determinantal point
process: expand the constraints and use `det (1 - A B) = det (1 - B A)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Tasep

/-- The indicator of `[a m, ∞)`. -/
def chi (a : ℕ → ℕ) (m z : ℕ) : ℝ := if a m ≤ z then 1 else 0

theorem abs_chi_le (a : ℕ → ℕ) (m z : ℕ) : |chi a m z| ≤ 1 := by
  unfold chi
  split_ifs <;> simp

theorem Rapid.mul_le_one {f c : ℕ → ℝ} (h : Rapid f) (hc : ∀ z, |c z| ≤ 1) :
    Rapid fun z => c z * f z := by
  intro r
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (h r)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hc z)) (by positivity)

theorem Rapid.add {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) : Rapid fun z => f z + g z := by
  intro r
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) ((hf r).add (hg r))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

theorem Rapid.of_eq_zero {f : ℕ → ℝ} (N : ℕ) (h : ∀ z, N ≤ z → f z = 0) : Rapid f := by
  intro r
  refine summable_of_ne_finset_zero (s := range N) fun z hz => ?_
  rw [h z (not_lt.1 fun h' => hz (mem_range.2 h')), abs_zero, mul_zero]

theorem sumFrom_add {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) :
    sumFrom (fun z => f z + g z) = fun z => sumFrom f z + sumFrom g z :=
  funext fun z => (hf.summable_shift z).tsum_add (hg.summable_shift z)

theorem sumFrom_sub {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) :
    sumFrom (fun z => f z - g z) = fun z => sumFrom f z - sumFrom g z :=
  funext fun z => (hf.summable_shift z).tsum_sub (hg.summable_shift z)

theorem Rapid.sub {f g : ℕ → ℝ} (hf : Rapid f) (hg : Rapid g) : Rapid fun z => f z - g z := by
  intro r
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) ((hf r).add (hg r))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)

/-- The point mass. -/
def delta (w z : ℕ) : ℝ := if z = w then 1 else 0

theorem rapid_delta (w : ℕ) : Rapid (delta w) :=
  Rapid.of_eq_zero (w + 1) fun z hz => if_neg (by omega)

/-- `T^r` of a function supported below `N`. -/
theorem sumFrom_iterate_cut (h : ℕ → ℝ) (N r : ℕ) (z : ℕ) :
    sumFrom^[r] (fun u => if u < N then h u else 0) z
      = ∑ w ∈ range N, sumFrom^[r] (delta w) z * h w := by
  have key : ∀ r, sumFrom^[r] (fun u => if u < N then h u else 0)
      = fun z => ∑ w ∈ range N, sumFrom^[r] (delta w) z * h w := by
    intro r
    induction r with
    | zero =>
      funext z
      simp only [Function.iterate_zero, id_eq, delta, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_range]
    | succ r ih =>
      funext z
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [ih]
      have hs : ∀ w ∈ range N,
          Summable fun j => sumFrom^[r] (delta w) (z + j) * h w := fun w _ =>
        (((rapid_delta w).iterate r).summable_shift z).mul_right _
      change ∑' j, ∑ w ∈ range N, sumFrom^[r] (delta w) (z + j) * h w = _
      rw [Summable.tsum_finsetSum hs]
      exact sum_congr rfl fun w _ => tsum_mul_right
  exact congrFun (key r) z

/-- The functions with the constraints of the levels above, by depth. -/
noncomputable def Hd (a : ℕ → ℕ) (n : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | d + 1 => sumFrom fun z => chi a (n - 1 - d) z * Hd a n f d z

theorem rapid_Hd (a : ℕ → ℕ) (n : ℕ) {f : ℕ → ℝ} (hf : Rapid f) : ∀ d, Rapid (Hd a n f d)
  | 0 => hf
  | d + 1 => ((rapid_Hd a n hf d).mul_le_one (abs_chi_le a _)).sumFrom

theorem Hd_succ_level (a : ℕ → ℕ) (n : ℕ) (f : ℕ → ℝ) (d : ℕ) :
    Hd a (n + 1) f (d + 1) = Hd a n (sumFrom fun z => chi a n z * f z) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : n + 1 - 1 - (d + 1) = n - 1 - d := by omega
    conv_lhs => rw [Hd, ih, e]
    rfl

/-- Moving the sums `∑_{w ≤ z}` of `g` to the other side. -/
theorem tsum_sum_range_mul {g h : ℕ → ℝ} (hg : PolyBound g) (hh : Rapid h) :
    ∑' z, (∑ w ∈ range (z + 1), g w) * h z = ∑' w, g w * sumFrom h w := by
  set P : ℕ × ℕ → ℝ := fun p => g p.1 * h (p.1 + p.2) with hP
  have hP' : Summable P := by
    obtain ⟨C, r, hC⟩ := hg
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0)
      simpa using this
    have key : Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ r * |h (p.1 + p.2)| := by
      rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff]
      refine (summable_sigma_of_nonneg fun p => mul_nonneg (pow_nonneg (by positivity) _) (abs_nonneg _)).2
        ⟨fun m => Summable.of_finite, ?_⟩
      refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun _ => mul_nonneg (pow_nonneg (by positivity) _) (abs_nonneg _))
        (fun m => ?_) (hh (r + 1))
      rw [tsum_fintype]
      have hb : ∀ p : antidiagonal m,
          ((fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ r * |h (p.1 + p.2)|) ∘
            (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ))) ⟨m, p⟩ ≤ ((m : ℝ) + 1) ^ r * |h m| := by
        intro p
        have hp := mem_antidiagonal.1 p.2
        have hle : (p : ℕ × ℕ).1 ≤ m := by omega
        change ((((p : ℕ × ℕ).1 : ℝ)) + 1) ^ r * |h ((p : ℕ × ℕ).1 + (p : ℕ × ℕ).2)| ≤ _
        rw [hp]
        gcongr
      refine (sum_le_sum fun p _ => hb p).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_coe, Nat.card_antidiagonal, nsmul_eq_mul]
      push_cast
      ring
    refine Summable.of_norm_bounded (key.mul_left C) fun p => ?_
    rw [Real.norm_eq_abs, hP, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  have h1 : ∑' p, P p = ∑' w, g w * sumFrom h w := by
    rw [hP'.tsum_prod]
    exact tsum_congr fun w => (tsum_mul_left : ∑' c, g w * h (w + c) = g w * ∑' c, h (w + c))
  have h2 : ∑' p, P p = ∑' z, (∑ w ∈ range (z + 1), g w) * h z := by
    rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq P]
    refine (((HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2
      hP').tsum_sigma).trans (tsum_congr fun m => ?_)
    rw [tsum_fintype]
    simp only [Function.comp_apply]
    have e : ∀ p : antidiagonal m,
        P ((HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)) ⟨m, p⟩) = g (p : ℕ × ℕ).1 * h m := by
      intro p
      change g (p : ℕ × ℕ).1 * h ((p : ℕ × ℕ).1 + (p : ℕ × ℕ).2) = _
      rw [mem_antidiagonal.1 p.2]
    rw [sum_congr rfl fun p _ => e p,
      sum_coe_sort (antidiagonal m) fun p => g p.1 * h m,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  rw [← h1, h2]

theorem polyBound_g (a : ℕ → ℕ) (n : ℕ) (k : Fin n) : PolyBound (g a n k) :=
  ⟨1, n, fun z => by simpa using abs_g_le a n k z⟩

/-- The pairing with `g`, moved to the side of `f`. -/
theorem tsum_g_mul (a : ℕ → ℕ) : ∀ (n : ℕ) (k : Fin n) (f : ℕ → ℝ), Rapid f →
    ∑' z, g a n k z * f z = ∑' z, chi a k z * Hd a n f (n - 1 - k) z := by
  intro n
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih =>
    intro k f hf
    induction k using Fin.lastCases with
    | last =>
      have e : n + 1 - 1 - n = 0 := by omega
      simp only [Fin.val_last, e, Hd]
      refine tsum_congr fun z => ?_
      rw [g_last]
      rfl
    | cast k =>
      have hk : (k : ℕ) < n := k.isLt
      have e : n + 1 - 1 - (k : ℕ) = (n - 1 - (k : ℕ)) + 1 := by omega
      have hf' : Rapid fun z => chi a n z * f z := hf.mul_le_one (abs_chi_le a _)
      rw [Fin.val_castSucc, e, Hd_succ_level, ← ih k _ hf'.sumFrom,
        ← tsum_sum_range_mul (polyBound_g a n k) hf']
      refine tsum_congr fun z => ?_
      rw [g_castSucc]
      unfold chi
      split_ifs <;> simp

/-- The unconstrained recursion. -/
theorem Hd_eq (a : ℕ → ℕ) (n : ℕ) {f : ℕ → ℝ} (hf : Rapid f) (d : ℕ) :
    Hd a n f d = fun z => sumFrom^[d] f z
      - ∑ e ∈ range d, sumFrom^[d - e]
          (fun u => if u < a (n - 1 - e) then Hd a n f e u else 0) z := by
  have hcut : ∀ e, Rapid fun u => if u < a (n - 1 - e) then Hd a n f e u else 0 := fun e =>
    Rapid.of_eq_zero (a (n - 1 - e)) fun z hz => if_neg (not_lt.2 hz)
  have hsumR : ∀ (s : Finset ℕ) (F : ℕ → ℕ → ℝ), (∀ e, Rapid (F e)) →
      Rapid (fun z => ∑ e ∈ s, F e z) ∧
        sumFrom (fun z => ∑ e ∈ s, F e z) = fun z => ∑ e ∈ s, sumFrom (F e) z := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Rapid.of_eq_zero 0 fun _ _ => rfl, funext fun z => ?_⟩
      simp [sumFrom]
    | insert x s hx ih =>
      simp only [sum_insert hx]
      refine ⟨(hF x).add ih.1, ?_⟩
      rw [sumFrom_add (hF x) ih.1, ih.2]
  induction d with
  | zero => funext z; simp [Hd]
  | succ d ih =>
    have hH := rapid_Hd a n hf d
    have e1 : (fun z => chi a (n - 1 - d) z * Hd a n f d z)
        = fun z => Hd a n f d z - (if z < a (n - 1 - d) then Hd a n f d z else 0) := by
      funext z
      unfold chi
      by_cases h : a (n - 1 - d) ≤ z
      · rw [if_pos h, if_neg (not_lt.2 h), one_mul, sub_zero]
      · rw [if_neg h, if_pos (not_le.1 h), zero_mul, sub_self]
    set F : ℕ → ℕ → ℝ := fun e => sumFrom^[d - e]
      (fun u => if u < a (n - 1 - e) then Hd a n f e u else 0) with hF
    have hFr : ∀ e, Rapid (F e) := fun e => (hcut e).iterate _
    have e2 : Hd a n f d = fun z => sumFrom^[d] f z - ∑ e ∈ range d, F e z := ih
    have k1 : Hd a n f (d + 1) = fun z => sumFrom (Hd a n f d) z
        - sumFrom (fun u => if u < a (n - 1 - d) then Hd a n f d u else 0) z := by
      rw [Hd, e1, sumFrom_sub hH (hcut d)]
    have k2 : sumFrom (Hd a n f d) = fun z => sumFrom (sumFrom^[d] f) z
        - ∑ e ∈ range d, sumFrom (F e) z := by
      conv_lhs => rw [e2]
      rw [sumFrom_sub (hf.iterate d) (hsumR _ F hFr).1, (hsumR _ F hFr).2]
    rw [k1, k2]
    funext z
    rw [sum_range_succ, Function.iterate_succ', Function.comp_apply]
    dsimp only
    have e3 : ∀ e ∈ range d, sumFrom (F e) z = sumFrom^[d + 1 - e]
        (fun u => if u < a (n - 1 - e) then Hd a n f e u else 0) z := by
      intro e he
      have : d + 1 - e = (d - e) + 1 := by
        have := mem_range.1 he
        omega
      rw [this, Function.iterate_succ', Function.comp_apply]
    have e4 : d + 1 - d = 1 := by omega
    rw [sum_congr rfl e3, e4, Function.iterate_one]
    ring

section Matrices

variable (a : ℕ → ℕ) (n : ℕ) (f : Fin n → ℕ → ℝ)

/-- The constrained points: a level and a site below the threshold. -/
abbrev Pts : Type := Σ m : Fin n, Fin (a m)

noncomputable def M0 : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => ∑' z, sumFrom^[n - 1 - (k : ℕ)] (f l) z

/-- The free sums below a constrained point: these are polynomials. -/
noncomputable def Am : Matrix (Fin n) (Pts a n) ℝ :=
  Matrix.of fun k p =>
    if (k : ℕ) ≤ p.1 then ∑' z, sumFrom^[(p.1 : ℕ) - k] (delta p.2) z else 0

/-- The block upper triangular part. -/
noncomputable def Lm : Matrix (Pts a n) (Pts a n) ℝ :=
  Matrix.of fun p q =>
    if (p.1 : ℕ) < q.1 then sumFrom^[(q.1 : ℕ) - p.1] (delta q.2) p.2 else 0

noncomputable def Bm : Matrix (Pts a n) (Fin n) ℝ :=
  Matrix.of fun p l => sumFrom^[n - 1 - (p.1 : ℕ)] (f l) p.2

noncomputable def Hm : Matrix (Pts a n) (Fin n) ℝ :=
  Matrix.of fun p l => Hd a n (f l) (n - 1 - (p.1 : ℕ)) p.2

/-- The kernel of Borodin, Ferrari, Prähofer and Sasamoto. -/
noncomputable def Kfin : Matrix (Pts a n) (Pts a n) ℝ :=
  Bm a n f * (M0 n f)⁻¹ * Am a n - Lm a n

/-- The sum over the levels above `m`, reindexed by depth. -/
theorem sum_above (m : ℕ) (hm : m < n) (F : ℕ → ℝ) :
    ∑ j : Fin n, (if m < (j : ℕ) then F j else 0)
      = ∑ e ∈ range (n - 1 - m), F (n - 1 - e) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if m < j then F j else 0) n, ← sum_filter]
  refine sum_nbij' (fun j => n - 1 - j) (fun e => n - 1 - e) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    omega
  · intro e he
    simp only [mem_filter, mem_range] at he ⊢
    omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    omega
  · intro e he
    simp only [mem_range] at he
    omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    have : n - 1 - (n - 1 - j) = j := by omega
    rw [this]

theorem Hm_add (hf : ∀ l, Rapid (f l)) : Hm a n f + Lm a n * Hm a n f = Bm a n f := by
  ext ⟨m, z⟩ l
  have hm : (m : ℕ) < n := m.isLt
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sigma]
  set F : ℕ → ℝ := fun j => sumFrom^[j - (m : ℕ)]
    (fun u => if u < a j then Hd a n (f l) (n - 1 - j) u else 0) z with hF
  have h1 : ∀ j : Fin n, ∑ w : Fin (a j), Lm a n ⟨m, z⟩ ⟨j, w⟩ * Hm a n f ⟨j, w⟩ l
      = if (m : ℕ) < j then F j else 0 := by
    intro j
    split_ifs with h
    · simp only [Lm, Hm, Matrix.of_apply, if_pos h, hF]
      rw [sumFrom_iterate_cut, ← Fin.sum_univ_eq_sum_range
        (fun w => sumFrom^[(j : ℕ) - m] (delta w) z * Hd a n (f l) (n - 1 - j) w) (a j)]
    · simp only [Lm, Matrix.of_apply, if_neg h, zero_mul, sum_const_zero]
  rw [sum_congr rfl fun j _ => h1 j, sum_above n m hm F]
  have h2 : ∀ e ∈ range (n - 1 - (m : ℕ)), F (n - 1 - e)
      = sumFrom^[n - 1 - (m : ℕ) - e]
        (fun u => if u < a (n - 1 - e) then Hd a n (f l) e u else 0) z := by
    intro e he
    have := mem_range.1 he
    have e1 : n - 1 - (n - 1 - e) = e := by omega
    have e2 : n - 1 - e - (m : ℕ) = n - 1 - (m : ℕ) - e := by omega
    simp only [hF, e1, e2]
  rw [sum_congr rfl h2]
  simp only [Hm, Bm, Matrix.of_apply]
  rw [congrFun (Hd_eq a n (hf l) (n - 1 - (m : ℕ))) z]
  ring

theorem M_eq (hf : ∀ l, Rapid (f l)) :
    (Matrix.of fun k l => ∑' z, g a n k z * f l z)
      = M0 n f - Am a n * Hm a n f := by
  ext k l
  have hk : (k : ℕ) < n := k.isLt
  rw [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sigma,
    tsum_g_mul a n k (f l) (hf l)]
  have hHr := fun d => rapid_Hd a n (hf l) d
  have hcut : ∀ (j d : ℕ), Rapid fun u => if u < a j then Hd a n (f l) d u else 0 := fun j d =>
    Rapid.of_eq_zero (a j) fun z hz => if_neg (not_lt.2 hz)
  set F : ℕ → ℝ := fun j => ∑' z, sumFrom^[j - (k : ℕ)]
    (fun u => if u < a j then Hd a n (f l) (n - 1 - j) u else 0) z with hF
  have h1 : ∀ j : Fin n, ∑ w : Fin (a j), Am a n k ⟨j, w⟩ * Hm a n f ⟨j, w⟩ l
      = if (k : ℕ) ≤ j then F j else 0 := by
    intro j
    split_ifs with h
    · simp only [Am, Hm, Matrix.of_apply, if_pos h, hF, sumFrom_iterate_cut]
      rw [Summable.tsum_finsetSum fun w _ =>
        (((rapid_delta w).iterate _).summable).mul_right _]
      simp only [tsum_mul_right]
      rw [← Fin.sum_univ_eq_sum_range (fun w => (∑' z, sumFrom^[(j : ℕ) - k] (delta w) z)
        * Hd a n (f l) (n - 1 - j) w) (a j)]
    · simp only [Am, Matrix.of_apply, if_neg h, zero_mul, sum_const_zero]
  rw [sum_congr rfl fun j _ => h1 j]
  have h2 : ∑ j : Fin n, (if (k : ℕ) ≤ j then F j else 0)
      = F k + ∑ e ∈ range (n - 1 - (k : ℕ)), F (n - 1 - e) := by
    rw [← sum_above n k hk F]
    have : ∀ j : Fin n, (if (k : ℕ) ≤ j then F j else 0)
        = (if j = k then F k else 0) + (if (k : ℕ) < j then F j else 0) := by
      intro j
      by_cases h : j = k
      · subst h
        simp
      · have h' : (j : ℕ) ≠ k := fun e => h (Fin.ext e)
        rw [if_neg h, zero_add]
        exact if_congr (by omega) rfl rfl
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq' univ k, if_pos (mem_univ _)]
  rw [h2]
  simp only [M0, Matrix.of_apply]
  set d : ℕ := n - 1 - (k : ℕ) with hd
  have hFk : F k = ∑' z, (if z < a k then Hd a n (f l) d z else 0) := by
    simp only [hF, Nat.sub_self, Function.iterate_zero, id_eq, ← hd]
  have h3 : ∑' z, chi a k z * Hd a n (f l) d z = ∑' z, Hd a n (f l) d z - F k := by
    rw [hFk, ← (hHr d).summable.tsum_sub (hcut k d).summable]
    refine tsum_congr fun z => ?_
    unfold chi
    by_cases h : a k ≤ z
    · rw [if_pos h, if_neg (not_lt.2 h), one_mul, sub_zero]
    · rw [if_neg h, if_pos (not_le.1 h), zero_mul, sub_self]
  have h4 : ∑' z, Hd a n (f l) d z = ∑' z, sumFrom^[d] (f l) z
      - ∑ e ∈ range d, F (n - 1 - e) := by
    have hterm : ∀ e, Rapid (sumFrom^[d - e]
        (fun u => if u < a (n - 1 - e) then Hd a n (f l) e u else 0)) := fun e =>
      (hcut _ e).iterate _
    rw [congrArg tsum (Hd_eq a n (hf l) d),
      ((hf l).iterate d).summable.tsum_sub (summable_sum fun e _ => (hterm e).summable),
      Summable.tsum_finsetSum fun e _ => (hterm e).summable]
    congr 1
    refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    have e1 : n - 1 - (n - 1 - e) = e := by omega
    have e2 : n - 1 - e - (k : ℕ) = d - e := by omega
    simp only [hF, e1, e2]
  rw [h3, h4]
  ring

theorem det_one_add_Lm : (1 + Lm a n).det = 1 := by
  have hb : (1 + Lm a n).BlockTriangular (fun p : Pts a n => p.1) := by
    intro p q h
    have h' : (q.1 : ℕ) < p.1 := h
    have hpq : p ≠ q := fun e => by
      rw [e] at h'
      exact lt_irrefl _ h'
    rw [Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add, Lm, Matrix.of_apply,
      if_neg (by omega)]
  rw [hb.det_fintype]
  refine prod_eq_one fun m _ => ?_
  have : (1 + Lm a n).toSquareBlock (fun p : Pts a n => p.1) m = 1 := by
    ext ⟨p, hp⟩ ⟨q, hq⟩
    change (1 + Lm a n) p q
      = (1 : Matrix {x : Pts a n // x.1 = m} {x : Pts a n // x.1 = m} ℝ) ⟨p, hp⟩ ⟨q, hq⟩
    rw [Matrix.add_apply]
    have h0 : Lm a n p q = 0 := by
      rw [Lm, Matrix.of_apply, if_neg]
      rw [hp, hq]
      exact lt_irrefl _
    rw [h0, add_zero]
    simp only [Matrix.one_apply, Subtype.mk.injEq]
  rw [this, Matrix.det_one]

/-- **The formula of Borodin, Ferrari, Prähofer and Sasamoto.** -/
theorem det_pairing_eq_det_one_sub (hf : ∀ l, Rapid (f l)) (h0 : (M0 n f).det = 1) :
    (Matrix.of fun k l => ∑' z, g a n k z * f l z).det = (1 - Kfin a n f).det := by
  set L1 : Matrix (Pts a n) (Pts a n) ℝ := 1 + Lm a n with hL1
  have hL : L1.det = 1 := det_one_add_Lm a n
  have hLu : IsUnit L1.det := hL ▸ isUnit_one
  have hM0u : IsUnit (M0 n f).det := h0 ▸ isUnit_one
  have hH : Hm a n f = L1⁻¹ * Bm a n f := by
    have h1 : L1 * Hm a n f = Bm a n f := by
      rw [hL1, Matrix.add_mul, Matrix.one_mul, Hm_add a n f hf]
    rw [← h1, Matrix.nonsing_inv_mul_cancel_left _ _ hLu]
  have h2 : M0 n f - Am a n * Hm a n f
      = M0 n f * (1 - ((M0 n f)⁻¹ * Am a n) * (L1⁻¹ * Bm a n f)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← hH, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hM0u]
  rw [M_eq a n f hf, h2, Matrix.det_mul, h0, one_mul, Matrix.det_one_sub_mul_comm]
  have h3 : 1 - L1⁻¹ * Bm a n f * ((M0 n f)⁻¹ * Am a n) = L1⁻¹ * (1 - Kfin a n f) := by
    have h4 : 1 - Kfin a n f = L1 - Bm a n f * (M0 n f)⁻¹ * Am a n := by
      rw [Kfin, hL1]
      abel
    rw [h4, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hLu, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h3, Matrix.det_mul, Matrix.det_nonsing_inv, hL, Ring.inverse_one, one_mul]

end Matrices

end FiniteRangeExclusion.Tasep
