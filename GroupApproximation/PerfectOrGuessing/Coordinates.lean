import GroupApproximation.TwoTapes.Recover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Replacing one coordinate

Sums over all functions `x : ι → κ`, where one coordinate `x k` is replaced by a fixed value.

* `sum_update`: replacing the coordinate `k` by `α` is the same as putting the weight `card κ` on the `x` with
  `x k = α`;
* `chi α k`: this weight minus `1`; for different `k` these functions are orthogonal, and `bessel_chi` is Bessel's
  inequality for them: a function on a product of many factors correlates with few single coordinates;
* `average_bound`: the final estimate of the proof, for functions `u`, `B` with values in matrices.  If `B` is close to
  `u`, if `u` and `B` have small inner products at different points, and if `B` hardly changes when one coordinate is
  replaced, then the closeness `δ` is at most the bound `t` for the inner products, up to small terms.
-/

namespace GroupApproximation.PerfectOrGuessing

open Matrix TwoTapes

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem sum_sum_update {M : Type*} [AddCommMonoid M] (k : ι) (F : (ι → κ) → M) :
    ∑ x, ∑ β, F (Function.update x k β) = Fintype.card κ • ∑ x, F x := by
  let e : (ι → κ) × κ ≃ (ι → κ) × κ :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h : ∑ p : (ι → κ) × κ, F (e p).1 = ∑ p : (ι → κ) × κ, F p.1 := e.sum_comp fun p => F p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  refine h.trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show ∑ _y : κ, F x = Fintype.card κ • F x
  rw [Finset.sum_const, Finset.card_univ]

/-- Replacing a coordinate by `α` puts the weight `card κ` on the points with this coordinate `α`. -/
theorem sum_update {M : Type*} [AddCommMonoid M] (k : ι) (α : κ) (F : (ι → κ) → M) :
    ∑ x, F (Function.update x k α) = Fintype.card κ • ∑ x, if x k = α then F x else 0 := by
  rw [← sum_sum_update k]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Function.update_self]
  rw [Finset.sum_ite_eq' Finset.univ α fun β => F (Function.update x k β), if_pos (Finset.mem_univ α)]

/-- The weight `card κ` on the points whose coordinate `k` is `α`, minus `1`. -/
def chi (α : κ) (k : ι) (x : ι → κ) : ℝ := (if x k = α then (Fintype.card κ : ℝ) else 0) - 1

theorem sum_update_sub {m n : Type*} (k : ι) (α : κ) (F : (ι → κ) → Matrix m n ℂ) :
    ∑ x, F (Function.update x k α) - ∑ x, F x = ∑ x, (chi α k x : ℂ) • F x := by
  rw [sum_update, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x k = α
  · rw [if_pos h, chi, if_pos h, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, sub_smul, one_smul,
      Nat.cast_smul_eq_nsmul]
  · rw [if_neg h, smul_zero, chi, if_neg h, zero_sub, zero_sub, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
      one_smul]

theorem sum_weight (α : κ) : ∑ β : κ, ((if β = α then (Fintype.card κ : ℝ) else 0) - 1) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ α fun _ => (Fintype.card κ : ℝ),
    if_pos (Finset.mem_univ α), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]

section Nonempty

variable [Nonempty κ]

omit [DecidableEq κ] in
theorem card_pos_real : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos

/-- `chi α k` is orthogonal to every function that does not depend on the coordinate `k`. -/
theorem sum_chi_mul (α : κ) (k : ι) {F : (ι → κ) → ℝ} (h : ∀ x β, F (Function.update x k β) = F x) :
    ∑ x, chi α k x * F x = 0 := by
  have h1 := sum_sum_update k fun x => chi α k x * F x
  have h2 : ∀ x : ι → κ, ∑ β, chi α k (Function.update x k β) * F (Function.update x k β) = 0 := by
    intro x
    simp only [chi, h, Function.update_self]
    rw [← Finset.sum_mul, sum_weight, zero_mul]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_const_zero, nsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left card_pos_real.ne'

theorem sum_chi (α : κ) (k : ι) : ∑ x, chi α k x = 0 := by
  have h := sum_chi_mul α k (F := fun _ => 1) fun _ _ => rfl
  simpa only [mul_one] using h

theorem sum_chi_sq (α : κ) (k : ι) :
    ∑ x, chi α k x * chi α k x = (Fintype.card (ι → κ) : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
  have h1 := sum_sum_update k fun x => chi α k x * chi α k x
  have h2 : ∀ x : ι → κ, ∑ β, chi α k (Function.update x k β) * chi α k (Function.update x k β)
      = (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
    intro x
    have h3 : ∀ β : κ, chi α k (Function.update x k β) * chi α k (Function.update x k β)
        = ((Fintype.card κ : ℝ) - 2) * ((if β = α then (Fintype.card κ : ℝ) else 0) - 1)
          + ((Fintype.card κ : ℝ) - 1) := by
      intro β
      rw [chi, Function.update_self]
      by_cases hβ : β = α
      · rw [if_pos hβ]
        ring
      · rw [if_neg hβ]
        ring
    rw [Finset.sum_congr rfl fun β _ => h3 β, Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h1
  refine mul_left_cancel₀ card_pos_real.ne' (h1.symm.trans ?_)
  ring

theorem sum_chi_chi (α : κ) (k l : ι) : ∑ x, chi α k x * chi α l x
    = if k = l then (Fintype.card (ι → κ) : ℝ) * ((Fintype.card κ : ℝ) - 1) else 0 := by
  by_cases h : k = l
  · rw [if_pos h, ← h, sum_chi_sq]
  · rw [if_neg h]
    refine sum_chi_mul α k fun x β => ?_
    rw [chi, chi, Function.update_of_ne (Ne.symm h)]

/-- **Bessel's inequality** for the functions `chi α k`. -/
theorem bessel_chi {P : Type*} [Fintype P] (α : κ) (M : Matrix P (ι → κ) ℂ) :
    ∑ k, ∑ p, ‖∑ x, (chi α k x : ℂ) * M p x‖ ^ 2
      ≤ (Fintype.card (ι → κ) : ℝ) * (Fintype.card κ : ℝ) * fsq M := by
  have hw : (0 : ℝ) < Fintype.card (ι → κ) := Nat.cast_pos.2 Fintype.card_pos
  have hq : (0 : ℝ) < Fintype.card κ := card_pos_real
  rcases (show 1 ≤ Fintype.card κ from Fintype.card_pos).eq_or_lt with h1 | h1
  · -- only one value: all the functions are `0`
    have h2 : ∀ (k : ι) (x : ι → κ), chi α k x = 0 := by
      intro k x
      have h3 : x k = α := Fintype.card_le_one_iff.1 h1.symm.le _ _
      have h4 : (Fintype.card κ : ℝ) = 1 := by rw [← h1, Nat.cast_one]
      rw [chi, if_pos h3, h4, sub_self]
    have h5 : ∑ k, ∑ p, ‖∑ x, (chi α k x : ℂ) * M p x‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p _ => ?_
      have h6 : ∑ x, (chi α k x : ℂ) * M p x = 0 := Finset.sum_eq_zero fun x _ => by
        rw [h2, Complex.ofReal_zero, zero_mul]
      rw [h6, norm_zero, zero_pow two_ne_zero]
    rw [h5]
    exact mul_nonneg (mul_pos hw hq).le (fsq_nonneg M)
  · have h2 : (1 : ℝ) < Fintype.card κ := by exact_mod_cast h1
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (Fintype.card (ι → κ) : ℝ) * ((Fintype.card κ : ℝ) - 1) := ⟨_, rfl⟩
    have ha0 : 0 < a := by
      rw [ha]
      exact mul_pos hw (sub_pos.2 h2)
    obtain ⟨V, hV⟩ : ∃ V : Matrix (ι → κ) ι ℂ, ∀ x k, V x k = (chi α k x : ℂ) :=
      ⟨fun x k => (chi α k x : ℂ), fun _ _ => rfl⟩
    have hVV : Vᴴ * V = diagonal fun _ => (a : ℂ) := by
      ext k l
      have h3 : (Vᴴ * V) k l = ((∑ x, chi α k x * chi α l x : ℝ) : ℂ) := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [conjTranspose_apply, hV, hV, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [h3, sum_chi_chi, diagonal_apply, ← ha]
      by_cases hkl : k = l
      · rw [if_pos hkl, if_pos hkl]
      · rw [if_neg hkl, if_neg hkl, Complex.ofReal_zero]
    have h3 := bessel (a := fun _ : ι => a) (fun _ => ha0) hVV M
    have h4 : ∑ k, ∑ p, ‖∑ x, (chi α k x : ℂ) * M p x‖ ^ 2 = a * ∑ l : ι, a⁻¹ * ∑ p, ‖(M * V) p l‖ ^ 2 := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
      have h5 : ∑ x, (chi α k x : ℂ) * M p x = (M * V) p k := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ => by rw [hV, mul_comm]
      rw [h5]
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h3 ha0.le).trans (mul_le_mul_of_nonneg_right ?_ (fsq_nonneg M))
    rw [ha]
    exact mul_le_mul_of_nonneg_left (by linarith) hw.le

/-! ### The number of coordinates with a given value -/

/-- The number of the coordinates of `z` that are equal to `o`. -/
def cnt (o : κ) (z : ι → κ) : ℝ := ∑ k, if z k = o then 1 else 0

omit [DecidableEq ι] [Fintype κ] [Nonempty κ] in
theorem cnt_nonneg (o : κ) (z : ι → κ) : 0 ≤ cnt o z :=
  Finset.sum_nonneg fun k _ => by by_cases h : z k = o <;> simp [h]

omit [DecidableEq ι] [Fintype κ] [Nonempty κ] in
theorem cnt_le (o : κ) (z : ι → κ) : cnt o z ≤ Fintype.card ι := by
  have h : cnt o z ≤ ∑ _k : ι, (1 : ℝ) := Finset.sum_le_sum fun k _ => by by_cases h : z k = o <;> simp [h]
  rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h

omit [DecidableEq ι] [Nonempty κ] in
theorem sum_chi_coord (o : κ) (z : ι → κ) : ∑ k, chi o k z = (Fintype.card κ : ℝ) * cnt o z - Fintype.card ι := by
  have h : ∀ k, chi o k z = (Fintype.card κ : ℝ) * (if z k = o then 1 else 0) - 1 := by
    intro k
    rw [chi]
    by_cases h : z k = o <;> simp [h]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, cnt]

theorem sum_dev (o : κ) : ∑ z : ι → κ, ((Fintype.card κ : ℝ) * cnt o z - Fintype.card ι) = 0 := by
  rw [Finset.sum_congr rfl fun z _ => (sum_chi_coord o z).symm, Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => sum_chi o k

theorem sum_dev_sq (o : κ) : ∑ z : ι → κ, ((Fintype.card κ : ℝ) * cnt o z - Fintype.card ι) ^ 2
    = Fintype.card ι * ((Fintype.card (ι → κ) : ℝ) * ((Fintype.card κ : ℝ) - 1)) := by
  have h1 : ∀ z : ι → κ, ((Fintype.card κ : ℝ) * cnt o z - Fintype.card ι) ^ 2
      = ∑ k, ∑ l, chi o k z * chi o l z := by
    intro z
    rw [← sum_chi_coord, sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  have h2 : ∀ k : ι, ∑ z : ι → κ, ∑ l, chi o k z * chi o l z
      = (Fintype.card (ι → κ) : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
    intro k
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => sum_chi_chi o k l, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ k)]
  rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The final estimate -/

section Average

variable {m n : Type*} [Fintype m] [Fintype n]

theorem two_mul_ip_le (s : ℝ) (A C : Matrix m n ℂ) : 2 * (s * ip A C) ≤ s ^ 2 * fsq A + fsq C := by
  have h := two_ip_le C ((s : ℂ) • A)
  rw [ip_smul_right, ip_comm C A, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- The sum of the values of `H` at the points where one of the coordinates `o` of `z` is replaced by `γ`. -/
def moved (o γ : κ) (H : (ι → κ) → Matrix m n ℂ) (z : ι → κ) : Matrix m n ℂ :=
  ∑ k, if z k = o then H (Function.update z k γ) else 0

omit [Nonempty κ] in
theorem sum_ip_moved (o γ : κ) (H C : (ι → κ) → Matrix m n ℂ) :
    ∑ k : ι, ∑ z : ι → κ, ip (H (Function.update z k γ)) (C (Function.update z k o))
      = (Fintype.card κ : ℝ) * ∑ z : ι → κ, ip (moved o γ H z) (C z) := by
  have h1 : ∀ k : ι, ∑ z : ι → κ, ip (H (Function.update z k γ)) (C (Function.update z k o))
      = (Fintype.card κ : ℝ) * ∑ z : ι → κ, if z k = o then ip (H (Function.update z k γ)) (C z) else 0 := by
    intro k
    have h2 := sum_update k o fun z : ι → κ => ip (H (Function.update z k γ)) (C z)
    simp only [Function.update_idem] at h2
    rw [h2, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [moved, ip_comm, ip_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : z k = o
  · rw [if_pos h, if_pos h, ip_comm]
  · rw [if_neg h, if_neg h]
    simp [ip]

/-- **The final estimate.** -/
theorem average_bound [Nonempty ι] {D δ t l ω : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (hl : 0 < l) (hω : 0 < ω) (o γ : κ)
    {u B : (ι → κ) → Matrix m n ℂ} (hu : ∀ z, fsq (u z) ≤ D) (hB : ∀ z, fsq (B z) ≤ D)
    (huB : ∀ z, δ * D ≤ ip (u z) (B z))
    (hmu : ∀ z, fsq (moved o γ u z) ≤ (cnt o z + t * cnt o z ^ 2) * D)
    (hmB : ∀ z, fsq (moved o γ B z) ≤ (cnt o z + t * cnt o z ^ 2) * D)
    (hT : ∑ k : ι, ∑ z : ι → κ, fsq (B (Function.update z k γ) - B (Function.update z k o))
      ≤ l ^ 2 * (Fintype.card ι * ((Fintype.card (ι → κ) : ℝ) * D))) :
    δ ≤ t + 2 * l + ω / 2 + (Fintype.card κ : ℝ) / Fintype.card ι * (t + Fintype.card κ + (2 * ω)⁻¹) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Fintype.card κ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Fintype.card (ι → κ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact card_pos_real
  have hN0 : 0 < N := by
    rw [hN]
    exact Nat.cast_pos.2 Fintype.card_pos
  have hw0 : 0 < w := by
    rw [hw]
    exact Nat.cast_pos.2 Fintype.card_pos
  have d1 := sum_dev (ι := ι) o
  have d2 := sum_dev_sq (ι := ι) o
  have d3 := fun z : ι → κ => cnt_le o z
  have hconst : ∀ c : ℝ, ∑ _z : ι → κ, c = w * c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hw]
  have hconst2 : ∀ c : ℝ, ∑ _k : ι, ∑ _z : ι → κ, c = N * (w * c) := by
    intro c
    rw [Finset.sum_congr rfl fun k _ => hconst c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hswap := fun H C : (ι → κ) → Matrix m n ℂ => sum_ip_moved o γ H C
  have hswap' : ∑ k : ι, ∑ z : ι → κ, fsq (B (Function.update z k o)) = q * ∑ z, cnt o z * fsq (B z) := by
    have h1 : ∀ k : ι, ∑ z : ι → κ, fsq (B (Function.update z k o)) = q * ∑ z, if z k = o then fsq (B z) else 0 := by
      intro k
      rw [sum_update k o fun z => fsq (B z), nsmul_eq_mul, hq]
    rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [cnt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : z k = o
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  rw [← hq, ← hN] at d1
  rw [← hq, ← hN, ← hw] at d2
  rw [← hN] at d3
  rw [← hN, ← hw] at hT
  rw [← hq] at hswap
  rw [← hq, ← hN]
  obtain ⟨r, hr⟩ : ∃ r, r = q / N := ⟨_, rfl⟩
  have hqr : q = N * r := by
    rw [hr]
    exact (mul_div_cancel₀ q hN0.ne').symm
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact (div_pos hq0 hN0).le
  obtain ⟨j, hj⟩ : ∃ j, j = (2 * ω)⁻¹ := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := by
    rw [hj]
    positivity
  have hjω : j * ω = 1 / 2 := by
    rw [hj, mul_inv, mul_assoc, inv_mul_cancel₀ hω.ne', mul_one, one_div]
  rw [← hr, ← hj]
  -- the relative number of coordinates `o`
  obtain ⟨a, ha⟩ : ∃ a : (ι → κ) → ℝ, ∀ z, a z = r * cnt o z := ⟨_, fun _ => rfl⟩
  have hdev : ∀ z, q * cnt o z - N = N * (a z - 1) := by
    intro z
    rw [ha, hqr]
    ring
  have a1 : ∑ z, (a z - 1) = 0 := by
    rw [Finset.sum_congr rfl fun z _ => hdev z, ← Finset.mul_sum] at d1
    exact (mul_eq_zero.1 d1).resolve_left hN0.ne'
  have a2 : ∑ z, (a z - 1) ^ 2 ≤ w * r := by
    have h1 : N ^ 2 * ∑ z, (a z - 1) ^ 2 = N * (w * (q - 1)) := by
      rw [← d2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hdev, mul_pow]
    have h2 : N ^ 2 * (w * r) = N * (w * q) := by
      rw [hqr]
      ring
    refine le_of_mul_le_mul_left ?_ (pow_pos hN0 2)
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hw0.le) hN0.le
  have a3 : ∑ z, a z ^ 2 ≤ w * (1 + r) := by
    have h1 : ∀ z, a z ^ 2 = 1 + 2 * (a z - 1) + (a z - 1) ^ 2 := fun z => by ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, a1,
      hconst]
    linarith
  -- the sums over `z`
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ z, fsq (B z) := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = q * r + t * (1 + r) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = ω / 2 + j * r := ⟨_, rfl⟩
  have hmove : ∀ H : (ι → κ) → Matrix m n ℂ, (∀ z, fsq (moved o γ H z) ≤ (cnt o z + t * cnt o z ^ 2) * D) →
      2 * ∑ k : ι, ∑ z : ι → κ, ip (H (Function.update z k γ)) (B (Function.update z k o))
        ≤ N * (w * (e₁ * D) + b) := by
    intro H hH
    have h1 : ∀ z, 2 * (r * ip (moved o γ H z) (B z)) ≤ (q * r + t * a z ^ 2) * D + fsq (B z) := by
      intro z
      refine (two_mul_ip_le r (moved o γ H z) (B z)).trans (add_le_add ?_ le_rfl)
      refine (mul_le_mul_of_nonneg_left (hH z) (sq_nonneg _)).trans ?_
      have h2 : r ^ 2 * cnt o z ≤ q * r := by
        refine (mul_le_mul_of_nonneg_left (d3 z) (sq_nonneg _)).trans_eq ?_
        rw [hqr]
        ring
      calc r ^ 2 * ((cnt o z + t * cnt o z ^ 2) * D)
          = (r ^ 2 * cnt o z + t * (r * cnt o z) ^ 2) * D := by ring
        _ ≤ (q * r + t * (r * cnt o z) ^ 2) * D := mul_le_mul_of_nonneg_right (add_le_add h2 le_rfl) hD.le
        _ = (q * r + t * a z ^ 2) * D := by rw [ha]
    have h3 : ∑ z, 2 * (r * ip (moved o γ H z) (B z)) ≤ w * (e₁ * D) + b := by
      refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
      rw [Finset.sum_add_distrib, ← hb, ← Finset.sum_mul, Finset.sum_add_distrib, hconst, ← Finset.mul_sum]
      refine add_le_add ?_ le_rfl
      have h4 := mul_le_mul_of_nonneg_left a3 ht
      calc (w * (q * r) + t * ∑ z, a z ^ 2) * D ≤ (w * (q * r) + t * (w * (1 + r))) * D :=
            mul_le_mul_of_nonneg_right (add_le_add le_rfl h4) hD.le
        _ = w * (e₁ * D) := by
          rw [he₁]
          ring
    rw [hswap]
    have h5 : 2 * (q * ∑ z, ip (moved o γ H z) (B z)) = N * ∑ z, 2 * (r * ip (moved o γ H z) (B z)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hqr]
      ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left h3 hN0.le
  -- replacing `B` at one of the two points by `B` at the other one
  have hchange : ∀ C : ι → (ι → κ) → Matrix m n ℂ, (∀ k z, fsq (C k z) ≤ D) →
      ∑ k : ι, ∑ z : ι → κ, ip (C k z) (B (Function.update z k γ) - B (Function.update z k o)) ≤ l * (N * (w * D)) := by
    intro C hC
    have h1 : ∀ (k : ι) (z : ι → κ), 2 * (l * ip (C k z) (B (Function.update z k γ) - B (Function.update z k o)))
        ≤ l ^ 2 * D + fsq (B (Function.update z k γ) - B (Function.update z k o)) := fun k z =>
      (two_mul_ip_le l _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (hC k z) (sq_nonneg l)) le_rfl)
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h1 k z
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    rw [hconst2] at h2
    refine le_of_mul_le_mul_left ?_ hl
    have h3 : l * (l * (N * (w * D))) = l ^ 2 * (N * (w * D)) := by ring
    have h4 : l ^ 2 * (N * (w * D)) = N * (w * (l ^ 2 * D)) := by ring
    rw [h3]
    linarith
  -- the lower bound
  have k1 : N * (w * (δ * D)) ≤ ∑ k : ι, ∑ z : ι → κ, ip (u (Function.update z k γ)) (B (Function.update z k o))
      + l * (N * (w * D)) := by
    rw [← hconst2 (δ * D)]
    refine le_trans ?_ (add_le_add le_rfl (hchange (fun k z => u (Function.update z k γ)) fun k z => hu _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← ip_add_right, add_sub_cancel]
    exact huB _
  have k2 := hmove u hmu
  -- the size of `B`
  have k3 : N * ∑ z, a z * fsq (B z)
      ≤ ∑ k : ι, ∑ z : ι → κ, ip (B (Function.update z k γ)) (B (Function.update z k o)) + l * (N * (w * D)) := by
    have h1 : N * ∑ z, a z * fsq (B z) = ∑ k : ι, ∑ z : ι → κ, fsq (B (Function.update z k o)) := by
      rw [hswap', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ha, hqr]
      ring
    rw [h1]
    refine le_trans ?_ (add_le_add le_rfl (hchange (fun k z => -B (Function.update z k o)) fun k z =>
      (fsq_neg _).trans_le (hB _)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have h2 : ∀ X Y : Matrix m n ℂ, fsq Y = ip X Y + ip (-Y) (X - Y) := by
      intro X Y
      have h3 : ip (-Y) (X - Y) = fsq Y - ip X Y := by
        have h4 := ip_add_right (-Y) (X - Y) Y
        rw [sub_add_cancel] at h4
        have h5 : ∀ Z : Matrix m n ℂ, ip (-Y) Z = -ip Y Z := fun Z => by
          simp [ip]
        rw [h5 X, h5 Y, ← fsq_eq_ip, ip_comm Y X] at h4
        linarith
      rw [h3]
      ring
    exact (h2 _ _).le
  have k4 := hmove B hmB
  have k5 : b ≤ ∑ z, a z * fsq (B z) + w * (e₂ * D) := by
    have h1 : ∀ z, fsq (B z) ≤ a z * fsq (B z) + (ω / 2 + j * (a z - 1) ^ 2) * D := by
      intro z
      have h2 : 1 - a z ≤ ω / 2 + j * (a z - 1) ^ 2 := by
        have h3 : j * (a z - 1 + ω) ^ 2 = ω / 2 + j * (a z - 1) ^ 2 - (1 - a z) := by
          calc j * (a z - 1 + ω) ^ 2 = j * (a z - 1) ^ 2 + 2 * (a z - 1) * (j * ω) + ω * (j * ω) := by ring
            _ = ω / 2 + j * (a z - 1) ^ 2 - (1 - a z) := by
              rw [hjω]
              ring
        have h4 : 0 ≤ j * (a z - 1 + ω) ^ 2 := mul_nonneg hj0 (sq_nonneg _)
        linarith
      have h5 : 0 ≤ ω / 2 + j * (a z - 1) ^ 2 := by positivity
      have h6 := mul_le_mul_of_nonneg_right h2 (fsq_nonneg (B z))
      have h7 := mul_le_mul_of_nonneg_left (hB z) h5
      linarith
    rw [hb]
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, hconst, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    have h8 := mul_le_mul_of_nonneg_left a2 hj0
    calc (w * (ω / 2) + j * ∑ z, (a z - 1) ^ 2) * D
        ≤ (w * (ω / 2) + j * (w * r)) * D := mul_le_mul_of_nonneg_right (add_le_add le_rfl h8) hD.le
      _ = w * (e₂ * D) := by
        rw [he₂]
        ring
  -- put together
  have k6 := mul_le_mul_of_nonneg_left k5 hN0.le
  have k7 : N * b ≤ N * (w * D) * (e₁ + 2 * l + 2 * e₂) := by linarith
  have k8 : N * (w * D) * δ ≤ N * (w * D) * (e₁ + 2 * l + e₂) := by linarith
  have k9 := le_of_mul_le_mul_left k8 (mul_pos hN0 (mul_pos hw0 hD))
  refine k9.trans_eq ?_
  rw [he₁, he₂]
  ring

end Average

end Nonempty

end

end GroupApproximation.PerfectOrGuessing
