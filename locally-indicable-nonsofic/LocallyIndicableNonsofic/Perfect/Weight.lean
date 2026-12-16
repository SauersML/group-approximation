/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Lamps.Reflection
public import Mathlib

/-!
# Giving weights to the basis vectors of a model

Let `φ` be an approximate representation on a space with the basis `n`, and let `h a` be a natural number for each `a` in `n`.
Take `h a` copies of the basis vector `a`, that is, the part of the direct sum of `H` copies of `φ` that is spanned by the vectors
`(a, l)` with `l < h a`.  Compress `φ` to this part and round to unitaries.

If the entries of the matrices `φ g` are small at all `(a, b)` for which `h a` and `h b` are not close, then the result is again an
approximate representation; and its trace is the weighted trace `∑ a, h a * (φ g) a a`.

* `leak`: what a unitary moves out of a part, and the errors of a compression in terms of it;
* `exists_pressed`: unitary matrices near the compressions, for any part from which little leaks;
* `spill`: a bound for `leak` in the case described above (`fsq_leak_le`);
* `spill_le`: this is small if the `h a` depend slowly on the eigenvalues of a diagonal matrix that nearly commutes with `φ g`;
* `exists_weighted`: the new approximate representation.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

open Matrix Lamps
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### Compressions -/

section compress

variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem fsq_id : fsq (1 : Matrix q q ℂ) = Fintype.card q := by
  have h : ∀ i j : q, ‖(1 : Matrix q q ℂ) i j‖ ^ 2 = if i = j then (1 : ℝ) else 0 := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    · rw [norm_one, one_pow]
    · rw [norm_zero, zero_pow two_ne_zero]
  simp only [fsq, h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- What `V` moves out of the space spanned by the columns of `J`. -/
def leak (J : Matrix p q ℂ) (V : Matrix p p ℂ) : Matrix p q ℂ := V * J - J * (Jᴴ * (V * J))

/-- The compression is nearly multiplicative. -/
theorem press_mul (J : Matrix p q ℂ) (V V' : Matrix p p ℂ) :
    Jᴴ * (V * V' * J) - Jᴴ * (V * J) * (Jᴴ * (V' * J)) = Jᴴ * (V * leak J V') := by
  rw [leak, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- The standard basis vectors with the names `f y`. -/
def cols (f : q → p) : Matrix p q ℂ := (1 : Matrix p p ℂ).submatrix id f

theorem mul_cols (f : q → p) (V : Matrix p p ℂ) : V * cols f = V.submatrix id f := by
  ext i j
  rw [Matrix.mul_apply]
  have h2 : ∀ k, V i k * cols f k j = if k = f j then V i k else 0 := fun k => by
    show V i k * (1 : Matrix p p ℂ) k (f j) = _
    rw [Matrix.one_apply]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
  exact (Finset.sum_congr rfl fun k _ => h2 k).trans
    ((Finset.sum_ite_eq' _ _ _).trans (ite_eq_left (Finset.mem_univ _)))

theorem cols_press (f : q → p) (V : Matrix p p ℂ) : (cols f)ᴴ * (V * cols f) = V.submatrix f f := by
  have h1 := mul_cols f V
  have h2 : (cols f)ᴴ = (1 : Matrix p p ℂ).submatrix f id := by
    rw [cols, conjTranspose_submatrix, conjTranspose_one]
  rw [h1, h2]
  ext i j
  rw [Matrix.mul_apply]
  have h3 : ∀ k, (1 : Matrix p p ℂ).submatrix f id i k * V.submatrix id f k j
      = if f i = k then V k (f j) else 0 := fun k => by
    show (1 : Matrix p p ℂ) (f i) k * V k (f j) = _
    rw [Matrix.one_apply]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  exact (Finset.sum_congr rfl fun k _ => h3 k).trans
    ((Finset.sum_ite_eq _ _ _).trans (ite_eq_left (Finset.mem_univ _)))

theorem cols_iso {f : q → p} (hf : Function.Injective f) : (cols f)ᴴ * cols f = 1 := by
  have h := cols_press f (1 : Matrix p p ℂ)
  rwa [Matrix.one_mul, submatrix_one f hf] at h

variable {J : Matrix p q ℂ} (hJ : Jᴴ * J = 1) {V : Matrix p p ℂ}

include hJ

theorem fsq_of_iso : fsq J = Fintype.card q := by
  have h3 := fsq_iso_mul hJ (1 : Matrix q q ℂ)
  rwa [Matrix.mul_one, fsq_id] at h3

theorem fsq_leak (hV : Vᴴ * V = 1) : fsq (leak J V) = Fintype.card q - fsq (Jᴴ * (V * J)) := by
  have h1 : ip (V * J) (J * (Jᴴ * (V * J))) = fsq (Jᴴ * (V * J)) := by
    rw [ip_comm, ip_mul_left, ← fsq_eq_ip]
  rw [leak, fsq_sub, h1, fsq_iso_mul hV, fsq_of_iso hJ, fsq_iso_mul hJ]
  ring

/-- The compression is nearly unitary. -/
theorem fsq_gram_le (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) :
    fsq ((Jᴴ * (V * J))ᴴ * (Jᴴ * (V * J)) - 1) ≤ fsq (leak J V) := by
  have h1 : (Jᴴ * (V * J))ᴴ * (Jᴴ * (V * J)) - 1 = -(Jᴴ * (Vᴴ * leak J V)) := by
    have h2 : Jᴴ * (Vᴴ * (V * J)) = 1 := by rw [← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hJ]
    rw [leak, Matrix.mul_sub, Matrix.mul_sub, h2, neg_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h1, fsq_neg]
  refine (fsq_iso_star_mul_le hJ _).trans_eq (fsq_iso_mul ?_ _)
  rw [conjTranspose_conjTranspose]
  exact hV'

/-- Multiplying on the right by a compression does not increase the norm. -/
theorem fsq_mul_press_le (hV' : V * Vᴴ = 1) (M : Matrix q q ℂ) : fsq (M * (Jᴴ * (V * J))) ≤ fsq M := by
  have h1 : M * (Jᴴ * (V * J)) = M * Jᴴ * V * J := by simp only [Matrix.mul_assoc]
  rw [h1]
  refine (fsq_mul_iso_le hJ _).trans_eq ?_
  rw [fsq_mul_coiso hV', fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact hJ)]

/-- **Rounding.**  If little leaks out of the part, then there are unitary matrices of the part near the compressions, and they are
nearly multiplicative. -/
theorem exists_pressed {G : Type} [Group G] {V : G → Matrix p p ℂ} (hV : ∀ g, (V g)ᴴ * V g = 1) (hV' : ∀ g, V g * (V g)ᴴ = 1)
    {t : ℝ} (ht : 0 < t) : ∃ ψ : G → unitaryGroup q ℂ,
      (∀ g, fsq (leak J (V g)) ≤ t → fsq ((ψ g : Matrix q q ℂ) - Jᴴ * (V g * J)) ≤ 3 * t) ∧
      ∀ g g', fsq (leak J (V g)) ≤ t → fsq (leak J (V g')) ≤ t → fsq (leak J (V (g * g'))) ≤ t →
        fsq ((V (g * g') - V g * V g') * J) ≤ t → fsq (err ψ g g') ≤ 52 * t := by
  obtain ⟨P, hP⟩ : ∃ P : G → Matrix q q ℂ, P = fun g => Jᴴ * (V g * J) := ⟨_, rfl⟩
  have hPg : ∀ g, P g = Jᴴ * (V g * J) := fun g => by rw [hP]
  choose ψ hψ using fun g => exists_round (P g) ht
  have hround : ∀ g, fsq (leak J (V g)) ≤ t → fsq ((ψ g : Matrix q q ℂ) - P g) ≤ 3 * t := fun g hg => by
    have h1 := hψ g
    have h2 : fsq ((P g)ᴴ * P g - 1) ≤ fsq (leak J (V g)) := by
      rw [hPg]
      exact fsq_gram_le hJ (hV g) (hV' g)
    linarith
  refine ⟨ψ, fun g hg => by rw [← hPg]; exact hround g hg, fun g g' h1 h2 h3 h4 => ?_⟩
  -- the compression is nearly multiplicative
  have e1 : P (g * g') - P g * P g' = Jᴴ * ((V (g * g') - V g * V g') * J) + Jᴴ * (V g * leak J (V g')) := by
    rw [← press_mul, hPg, hPg, hPg, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have b1 : fsq (P (g * g') - P g * P g') ≤ 4 * t := by
    rw [e1]
    refine (fsq_add_le _ _).trans ?_
    have h5 := (fsq_iso_star_mul_le hJ ((V (g * g') - V g * V g') * J)).trans h4
    have h6 : fsq (Jᴴ * (V g * leak J (V g'))) ≤ t := by
      refine (fsq_iso_star_mul_le hJ _).trans ?_
      rw [fsq_iso_mul (hV g)]
      exact h2
    linarith
  -- and rounding adds little
  have e2 : err ψ g g' = ((ψ (g * g') : Matrix q q ℂ) - P (g * g') + (P (g * g') - P g * P g'))
      - (((ψ g : Matrix q q ℂ) - P g) * P g' + (ψ g : Matrix q q ℂ) * ((ψ g' : Matrix q q ℂ) - P g')) := by
    rw [err, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have b2 := fsq_add_le ((ψ (g * g') : Matrix q q ℂ) - P (g * g')) (P (g * g') - P g * P g')
  have b3 := fsq_add_le (((ψ g : Matrix q q ℂ) - P g) * P g') ((ψ g : Matrix q q ℂ) * ((ψ g' : Matrix q q ℂ) - P g'))
  have b4 : fsq (((ψ g : Matrix q q ℂ) - P g) * P g') ≤ fsq ((ψ g : Matrix q q ℂ) - P g) := by
    have h5 := fsq_mul_press_le hJ (hV' g') ((ψ g : Matrix q q ℂ) - P g)
    rw [hPg g']
    exact h5
  rw [fsq_unit_mul] at b3
  rw [e2]
  refine (fsq_sub_le _ _).trans ?_
  linarith [hround g h1, hround g' h2, hround (g * g') h3]

end compress

/-! ### Several copies -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The direct sum of `H` copies. -/
def amp (H : ℕ) (U : Matrix n n ℂ) : Matrix (n × Fin H) (n × Fin H) ℂ := blockDiagonal fun _ => U

section copies

variable {H : ℕ}

theorem amp_mul (U V : Matrix n n ℂ) : amp H (U * V) = amp H U * amp H V := blockDiagonal_mul _ _

theorem amp_star (U : Matrix n n ℂ) : (amp H U)ᴴ = amp H Uᴴ := blockDiagonal_conjTranspose _

theorem amp_one : amp H (1 : Matrix n n ℂ) = 1 := blockDiagonal_one

theorem amp_sub (U V : Matrix n n ℂ) : amp H (U - V) = amp H U - amp H V := blockDiagonal_sub _ _

theorem amp_left (U : unitaryGroup n ℂ) : (amp H (U : Matrix n n ℂ))ᴴ * amp H (U : Matrix n n ℂ) = 1 := by
  rw [amp_star, ← amp_mul, unit_left, amp_one]

theorem amp_right (U : unitaryGroup n ℂ) : amp H (U : Matrix n n ℂ) * (amp H (U : Matrix n n ℂ))ᴴ = 1 := by
  rw [amp_star, ← amp_mul, unit_right, amp_one]

theorem fsq_amp (U : Matrix n n ℂ) : fsq (amp H U) = H * fsq U := by
  have h : ∀ (i : n) (m : Fin H) (j : n) (m' : Fin H), ‖amp H U (i, m) (j, m')‖ ^ 2
      = if m = m' then ‖U i j‖ ^ 2 else 0 := fun i m j m' => by
    rw [amp, blockDiagonal_apply]
    show ‖if m = m' then U i j else 0‖ ^ 2 = _
    split_ifs
    · rfl
    · rw [norm_zero, zero_pow two_ne_zero]
  simp only [fsq, Fintype.sum_prod_type, h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]

end copies

/-- `h a` copies of each `a`. -/
abbrev Lev (h : n → ℕ) : Type := Σ a, Fin (h a)

section levels

variable {h : n → ℕ} {H : ℕ} (hH : ∀ a, h a ≤ H)

def lev (x : Lev h) : n × Fin H := (x.1, Fin.castLE (hH x.1) x.2)

theorem lev_inj : Function.Injective (lev hH) := by
  rintro ⟨a, l⟩ ⟨b, l'⟩ e
  have h1 : a = b := congrArg Prod.fst e
  subst h1
  have h2 : (l : ℕ) = l' := congrArg (fun x : n × Fin H => (x.2 : ℕ)) e
  have h3 : l = l' := Fin.ext h2
  rw [h3]

theorem amp_lev (U : Matrix n n ℂ) (x y : Lev h) :
    amp H U (lev hH x) (lev hH y) = if (x.2 : ℕ) = y.2 then U x.1 y.1 else 0 := by
  have h1 : (lev hH x).2 = (lev hH y).2 ↔ (x.2 : ℕ) = y.2 := Fin.ext_iff
  rw [amp, blockDiagonal_apply]
  by_cases hxy : (x.2 : ℕ) = y.2
  · rw [ite_eq_left (h1.2 hxy), ite_eq_left hxy]
    rfl
  · rw [ite_eq_right fun e => hxy (h1.1 e), ite_eq_right hxy]

theorem card_lev (h : n → ℕ) : (Fintype.card (Lev h) : ℝ) = ∑ a, (h a : ℝ) := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_fin]

/-- The trace becomes a weighted trace. -/
theorem trace_lev (U : Matrix n n ℂ) :
    trace ((amp H U).submatrix (lev hH) (lev hH)) = ∑ a, (h a : ℂ) * U a a := by
  have h1 : ∀ x : Lev h, (amp H U).submatrix (lev hH) (lev hH) x x = U x.1 x.1 := fun x => by
    rw [submatrix_apply, amp_lev, ite_eq_left rfl]
  simp only [trace, diag_apply, h1, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem count_le (p q : ℕ) : (q : ℝ) - |(p : ℝ) - q|
    ≤ ∑ l : Fin p, ∑ l' : Fin q, if (l : ℕ) = l' then (1 : ℝ) else 0 := by
  rw [Finset.sum_comm]
  have h1 : ∀ l' : Fin q, (∑ l : Fin p, if (l : ℕ) = l' then (1 : ℝ) else 0) = if (l' : ℕ) < p then 1 else 0 := by
    intro l'
    by_cases h : (l' : ℕ) < p
    · rw [ite_eq_left h, Finset.sum_eq_single (⟨l', h⟩ : Fin p)]
      · rw [ite_eq_left rfl]
      · intro l _ hl
        exact ite_eq_right fun e => hl (Fin.ext e)
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun l _ => ite_eq_right fun e : (l : ℕ) = (l' : ℕ) => h (lt_of_eq_of_lt e.symm l.isLt)
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < p then (1 : ℝ) else 0) q, Finset.sum_boole]
  have h2 : (Finset.range q).filter (fun i => i < p) = Finset.range (min q p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [h2, Finset.card_range, Nat.cast_min]
  rcases le_total (p : ℝ) q with h | h
  · rw [abs_of_nonpos (by linarith), min_eq_right h]
    linarith
  · rw [abs_of_nonneg (by linarith), min_eq_left h]
    linarith

theorem col_sum (U : unitaryGroup n ℂ) (b : n) : ∑ a, ‖(U : Matrix n n ℂ) a b‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun (unit_left U) b) b
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ((∑ a, ‖(U : Matrix n n ℂ) a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact_mod_cast h2

theorem fsq_unitary (U : unitaryGroup n ℂ) : fsq (U : Matrix n n ℂ) = Fintype.card n := by
  have h1 := fsq_unit_mul U (1 : Matrix n n ℂ)
  rwa [Matrix.mul_one, fsq_id] at h1

/-- How much the matrix `U` sends from `b` to `a` with `h a` different from `h b`. -/
def spill (h : n → ℕ) (U : Matrix n n ℂ) : ℝ := ∑ a, ∑ b, |(h a : ℝ) - h b| * ‖U a b‖ ^ 2

theorem fsq_leak_le (U : unitaryGroup n ℂ) :
    fsq (leak (cols (lev hH)) (amp H (U : Matrix n n ℂ))) ≤ spill h (U : Matrix n n ℂ) := by
  rw [fsq_leak (cols_iso (lev_inj hH)) (amp_left U), cols_press]
  have h1 : fsq ((amp H (U : Matrix n n ℂ)).submatrix (lev hH) (lev hH))
      = ∑ a, ∑ b, (∑ l : Fin (h a), ∑ l' : Fin (h b), if (l : ℕ) = l' then (1 : ℝ) else 0)
          * ‖(U : Matrix n n ℂ) a b‖ ^ 2 := by
    have h2 : ∀ x y : Lev h, ‖(amp H (U : Matrix n n ℂ)).submatrix (lev hH) (lev hH) x y‖ ^ 2
        = (if (x.2 : ℕ) = y.2 then (1 : ℝ) else 0) * ‖(U : Matrix n n ℂ) x.1 y.1‖ ^ 2 := fun x y => by
      rw [submatrix_apply, amp_lev]
      split_ifs
      · rw [one_mul]
      · rw [norm_zero, zero_mul, zero_pow two_ne_zero]
    simp only [fsq, h2, Fintype.sum_sigma, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 : (Fintype.card (Lev h) : ℝ) = ∑ a, ∑ b, (h b : ℝ) * ‖(U : Matrix n n ℂ) a b‖ ^ 2 := by
    rw [card_lev, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, col_sum U b, mul_one]
  rw [h1, h3, spill, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith [count_le (h a) (h b)]

end levels

/-- **Little is spilled** if `h` depends slowly on the entries of a diagonal matrix that nearly commutes with `U`. -/
theorem spill_le {κ : n → ℝ} {D : Matrix n n ℂ} (hD : D = diagonal fun a => (κ a : ℂ)) {h : n → ℕ} {L η : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hh : ∀ a b, |(h a : ℝ) - h b| ≤ L * |κ a - κ b| + 1) (U : unitaryGroup n ℂ) :
    spill h (U : Matrix n n ℂ) ≤ (L * η + 1) * Fintype.card n
      + L / η * fsq (D * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * D) := by
  have h1 : ∀ a b, |(h a : ℝ) - h b| * ‖(U : Matrix n n ℂ) a b‖ ^ 2 ≤ (L * η + 1) * ‖(U : Matrix n n ℂ) a b‖ ^ 2
      + L / η * ‖(D * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * D) a b‖ ^ 2 := by
    intro a b
    have e : ‖(D * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * D) a b‖ ^ 2
        = |κ a - κ b| ^ 2 * ‖(U : Matrix n n ℂ) a b‖ ^ 2 := by
      rw [hD, Matrix.sub_apply, diagonal_mul, mul_diagonal]
      have e1 : (κ a : ℂ) * (U : Matrix n n ℂ) a b - (U : Matrix n n ℂ) a b * (κ b : ℂ)
          = ((κ a - κ b : ℝ) : ℂ) * (U : Matrix n n ℂ) a b := by
        rw [Complex.ofReal_sub]
        ring
      rw [e1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨x, hx⟩ : ∃ x, x = |κ a - κ b| := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; exact abs_nonneg _
    have h2 : x ≤ η + x ^ 2 / η := by
      have h3 : x * η ≤ (η + x ^ 2 / η) * η := by
        rw [add_mul, div_mul_cancel₀ _ hη.ne']
        nlinarith [mul_nonneg hx0 hη.le, sq_nonneg (x - η)]
      exact le_of_mul_le_mul_right h3 hη
    have h4 := hh a b
    rw [e, ← hx]
    rw [← hx] at h4
    have h5 : |(h a : ℝ) - h b| ≤ L * (η + x ^ 2 / η) + 1 := by linarith [mul_le_mul_of_nonneg_left h2 hL]
    refine (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans_eq ?_
    ring
  have h2 : spill h (U : Matrix n n ℂ) ≤ ∑ a, ∑ b, ((L * η + 1) * ‖(U : Matrix n n ℂ) a b‖ ^ 2
      + L / η * ‖(D * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * D) a b‖ ^ 2) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
  refine h2.trans_eq ?_
  rw [← fsq_unitary U, fsq, fsq]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-! ### The weighted approximate representation -/

variable {G : Type} [Group G]

/-- **The weighted representation.** -/
theorem exists_weighted (φ : G → unitaryGroup n ℂ) {h : n → ℕ} {H : ℕ} (hH : ∀ a, h a ≤ H) {t : ℝ} (ht : 0 < t) :
    ∃ ψ : G → unitaryGroup (Lev h) ℂ,
      (∀ g, spill h (φ g : Matrix n n ℂ) ≤ t → fsq ((ψ g : Matrix (Lev h) (Lev h) ℂ)
        - (amp H (φ g : Matrix n n ℂ)).submatrix (lev hH) (lev hH)) ≤ 3 * t) ∧
      ∀ g g', spill h (φ g : Matrix n n ℂ) ≤ t → spill h (φ g' : Matrix n n ℂ) ≤ t →
        spill h (φ (g * g') : Matrix n n ℂ) ≤ t → H * fsq (err φ g g') ≤ t → fsq (err ψ g g') ≤ 52 * t := by
  have hJ := cols_iso (lev_inj hH)
  obtain ⟨ψ, h1, h2⟩ := exists_pressed hJ (V := fun g => amp H (φ g : Matrix n n ℂ)) (fun g => amp_left (φ g))
    (fun g => amp_right (φ g)) ht
  refine ⟨ψ, fun g hg => ?_, fun g g' hg hg' hgg h => ?_⟩
  · rw [← cols_press]
    exact h1 g ((fsq_leak_le hH (φ g)).trans hg)
  · refine h2 g g' ((fsq_leak_le hH (φ g)).trans hg) ((fsq_leak_le hH (φ g')).trans hg') ((fsq_leak_le hH _).trans hgg) ?_
    have e : amp H (φ (g * g') : Matrix n n ℂ) - amp H (φ g : Matrix n n ℂ) * amp H (φ g' : Matrix n n ℂ)
        = amp H (err φ g g') := by
      rw [err, amp_sub, amp_mul]
    refine (le_of_eq (congrArg (fun M : Matrix (n × Fin H) (n × Fin H) ℂ => fsq (M * cols (lev hH))) e)).trans ((fsq_mul_iso_le hJ _).trans ?_)
    rw [fsq_amp]
    exact h

end

end LocallyIndicableNonsofic.Perfect
