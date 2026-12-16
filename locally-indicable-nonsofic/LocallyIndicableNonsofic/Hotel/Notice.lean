/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Hotel.Paths
public import LocallyIndicableNonsofic.Near
public import LocallyIndicableNonsofic.Reciprocity
public import LocallyIndicableNonsofic.Energy
public import Mathlib

/-!
# Tools for the hidden switches

`v` is an orthogonal list with squared norms `a`, that is, the pieces of a full symmetric list `Y`.  Let `R_i` be the right
multiplication by `v i`.  The score `m_Y(Z)` says how badly `R_i` can be predicted on the members of `Z`: it is the least value
of `∑ i, (∑ q, |(R_i - F_i) (Z q)| ^ 2 + a i * |F_i| ^ 2)` over all linear rules `F_i`, in normalised norms.  Here norms are plain,
so `sc v a (cov Z)` is `d * m_Y(Z)`.

* `finely_cut_le`: finely cut parts are expensive;
* `weight_sub_le`: the products of a part of a list with the pieces depend on the list with Lipschitz constant `2`;
* `cj`, `keep`: conjugation by a unitary matrix, and the average with it, as matrices;
* `ask`: we ask a matrix some questions, one after the other, until one of them is answered by "minus";
* `weight_hidden`: in the list with the hidden switches, the good rows have at least `5/8` of the weight.

`Perfect/Phase.lean` uses them to show that hidden switches are noticed.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Hotel

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The length of a matrix -/

section general

variable {k l m κ : Type*} [Fintype k] [Fintype l] [Fintype m] [Fintype κ]

/-- The plain Hilbert--Schmidt norm. -/
def len (M : Matrix k l ℂ) : ℝ := √(fsq M)

theorem len_add_le (A B : Matrix k l ℂ) : len (A + B) ≤ len A + len B := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [len, len, fsq_add, add_sq, Real.sq_sqrt (fsq_nonneg A), Real.sq_sqrt (fsq_nonneg B)]
  linarith [ip_le A B]

theorem len_half (A : Matrix k l ℂ) : len (((1 / 2 : ℝ) : ℂ) • A) = 1 / 2 * len A := by
  rw [len, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), len]

theorem rsmul_eq (r : ℝ) (M : Matrix k l ℂ) : r • M = (r : ℂ) • M := by
  ext i j
  simp

/-- The best guess for one matrix: the cost is at least `s / (s + t)` times the squared norm. -/
theorem fit_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (P Q : Matrix k l ℂ) :
    s / (s + t) * fsq P ≤ fsq (P - Q) + s * (t⁻¹ * fsq Q) := by
  have hst := add_pos hs ht
  have h1 := fsq_nonneg ((t : ℂ) • P - ((s + t : ℝ) : ℂ) • Q)
  rw [fsq_sub, ip_smul_right, ip_comm ((t : ℂ) • P), ip_smul_right, ip_comm Q, fsq_smul, fsq_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  rw [fsq_sub, div_mul_eq_mul_div, div_le_iff₀ hst]
  have h2 := mul_nonneg (inv_nonneg.2 ht.le) h1
  have h3 : t⁻¹ * (t ^ 2 * fsq P - 2 * ((s + t) * (t * ip P Q)) + (s + t) ^ 2 * fsq Q)
      = (t⁻¹ * t) * t * fsq P - 2 * (s + t) * (t⁻¹ * t) * ip P Q
        + ((t⁻¹ * t) * (s + t) + s * t⁻¹ * (s + t)) * fsq Q := by ring
  rw [h3, inv_mul_cancel₀ ht.ne'] at h2
  linarith

/-! ### Projections, and the questions -/

variable [DecidableEq m]

/-- `P 0 * P 1 * ⋯ * P (i - 1) * (1 - P i)`: the questions before `i` are answered by "plus", the question `i` by
"minus". -/
def ask : ∀ n : ℕ, (Fin n → Matrix m m ℂ) → Fin n → Matrix m m ℂ
  | 0, _ => fun i => i.elim0
  | n + 1, P => Fin.cons (α := fun _ => Matrix m m ℂ) (1 - P 0) fun i => P 0 * ask n (fun j => P j.succ) i

theorem ask_zero {n : ℕ} (P : Fin (n + 1) → Matrix m m ℂ) : ask (n + 1) P 0 = 1 - P 0 := rfl

theorem ask_succ {n : ℕ} (P : Fin (n + 1) → Matrix m m ℂ) (i : Fin n) :
    ask (n + 1) P i.succ = P 0 * ask n (fun j => P j.succ) i := rfl

end general

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {v : ι → Mat d} {a : ι → ℝ}

/-! ### Lists -/

theorem len_col (X : κ → Mat d) : len (colMat X) = √(d : ℝ) * lnorm X := by
  rw [len, fsq_col, sum_fsq_eq, ← lnorm_sq, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg X)]

theorem lnorm_le_of_len {X : κ → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : len (colMat X) ≤ r * √(d : ℝ)) : lnorm X ≤ r := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h1 : lnorm X = 0 := by simp [lnorm, lsq, msq]
    rw [h1]
    exact hr
  · have h0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
    rw [len_col, mul_comm (√(d : ℝ))] at h
    exact le_of_mul_le_mul_right h h0

/-- Finely cut parts are expensive.  For each `h`, the part `s h` of `Z` is finely cut, compared with the
piece `v h`; the rows of `M` are matrices `m`. -/
theorem finely_cut_le (Z : κ → Mat d) (s : ι → Finset κ) {t : ℝ} (ht : 0 < t)
    (h : ∀ h, ∀ M : Matrix (Vx d) (Vx d) ℂ, ∑ q ∈ s h, fsq (M * vecM (Z q)) ≤ t * a h * fsq M) :
    1 / (1 + t) * ∑ h, ∑ q ∈ s h, fsq (Z q * v h) ≤ sc v a (cov Z) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  show _ ≤ rcost (Rm (v i)) (cov Z) (a i) (rfit (Rm (v i)) (cov Z) (a i))
  generalize rfit (Rm (v i)) (cov Z) (a i) = B
  -- the rule `B` is not small, because it has to be large on a finely cut part
  have h1 : t⁻¹ * ∑ q ∈ s i, fsq (B * vecM (Z q)) ≤ a i * fsq B := by
    have h2 := mul_le_mul_of_nonneg_left (h i B) (inv_nonneg.2 ht.le)
    rwa [mul_assoc t, inv_mul_cancel_left₀ ht.ne'] at h2
  -- we leave out the members that are not in the part
  have h3 : ∑ q ∈ s i, fsq ((Rm (v i) - B) * vecM (Z q)) ≤ ∑ q, fsq ((Rm (v i) - B) * vecM (Z q)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => fsq_nonneg _
  have h4 : ∀ q, 1 / (1 + t) * fsq (Z q * v i)
      ≤ fsq ((Rm (v i) - B) * vecM (Z q)) + 1 * (t⁻¹ * fsq (B * vecM (Z q))) := fun q => by
    have e : (Rm (v i) - B) * vecM (Z q) = vecM (Z q * v i) - B * vecM (Z q) := by
      rw [Matrix.sub_mul, Rm_mul_vecM]
    rw [e, ← fsq_vecM (Z q * v i)]
    exact fit_le one_pos ht _ _
  have h5 := Finset.sum_le_sum fun q (_ : q ∈ s i) => h4 q
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h5
  simp only [one_mul] at h5
  rw [← Finset.mul_sum] at h5
  rw [rcost, ← fsq_mul_col, fsq_mul_split]
  linarith

/-- The products of a part of a list with the pieces depend on the list with Lipschitz constant `2`. -/
theorem weight_sub_le (hv : IsOrth v a) (s : ι → Finset κ) {X : κ → Mat d} (X' : κ → Mat d) (hX : lnorm X ≤ 1) :
    ∑ h, ∑ q ∈ s h, fsq (X q * v h) ≤ ∑ h, ∑ q ∈ s h, fsq (X' q * v h) + 2 * d * lnorm (X - X') := by
  have h1 : ∀ h q, fsq (X q * v h)
      ≤ fsq (X' q * v h) + 2 * (√(fsq (X q * v h)) * √(fsq ((X - X') q * v h))) := fun h q => by
    have e : X' q * v h = X q * v h - (X - X') q * v h := by
      rw [Pi.sub_apply, Matrix.sub_mul, sub_sub_cancel]
    rw [e, fsq_sub]
    linarith [ip_le (X q * v h) ((X - X') q * v h), fsq_nonneg ((X - X') q * v h)]
  have h2 : ∀ Y : κ → Mat d, ∑ p : ι × κ, fsq (Y p.2 * v p.1) = d * lnorm Y ^ 2 := fun Y => by
    rw [Fintype.sum_prod_type, Finset.sum_comm, lnorm_sq, ← sum_fsq_eq]
    exact Finset.sum_congr rfl fun q _ => sum_fsq_list_mul hv.right (Y q)
  have h3 : ∑ h, ∑ q, √(fsq (X q * v h)) * √(fsq ((X - X') q * v h)) ≤ d * lnorm (X - X') := by
    have h4 : ∑ p : ι × κ, √(fsq (X p.2 * v p.1)) * √(fsq ((X - X') p.2 * v p.1))
        ≤ √(∑ p : ι × κ, fsq (X p.2 * v p.1)) * √(∑ p : ι × κ, fsq ((X - X') p.2 * v p.1)) :=
      Real.sum_sqrt_mul_sqrt_le Finset.univ (fun p => fsq_nonneg _) fun p => fsq_nonneg _
    rw [h2 X, h2 (X - X'), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg _),
      Real.sqrt_sq (lnorm_nonneg _), mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Fintype.sum_prod_type] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
    exact mul_le_of_le_one_left (lnorm_nonneg _) hX
  have h5 : ∑ h, ∑ q ∈ s h, √(fsq (X q * v h)) * √(fsq ((X - X') q * v h))
      ≤ ∑ h, ∑ q, √(fsq (X q * v h)) * √(fsq ((X - X') q * v h)) :=
    Finset.sum_le_sum fun h _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h6 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => Finset.sum_le_sum fun q (_ : q ∈ s h) => h1 h q
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h6
  linarith

/-! ### Conjugation by a check -/

/-- `m ↦ w * m * wᴴ` as one matrix. -/
def cj (w : UMat d) : Matrix (Vx d) (Vx d) ℂ := Rm (w : Mat d)ᴴ * Lm (w : Mat d)

theorem cj_col (w : UMat d) (X : κ → Mat d) : cj w * colMat X = colMat (lconj w X) := by
  rw [cj, Matrix.mul_assoc, Lm_mul_col, Rm_mul_col]
  rfl

theorem cj_iso (w : UMat d) : (cj w)ᴴ * cj w = 1 := by
  have h1 : (Rm (w : Mat d)ᴴ)ᴴ * Rm (w : Mat d)ᴴ = 1 := by
    rw [Rm_conj, conjTranspose_conjTranspose, ← Rm_mul, coe_conjTranspose_mul, Rm_one]
  have h2 : (Lm (w : Mat d))ᴴ * Lm (w : Mat d) = 1 := by
    rw [Lm_conj, ← Lm_mul, coe_conjTranspose_mul, Lm_one]
  calc (cj w)ᴴ * cj w = (Lm (w : Mat d))ᴴ * ((Rm (w : Mat d)ᴴ)ᴴ * Rm (w : Mat d)ᴴ) * Lm (w : Mat d) := by
        rw [cj, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, h2]

/-- How far `w` moves a list depends on its covariance only. -/
theorem lnorm_lconj_sub_congr {Y : κ → Mat d} (h : cov v = cov Y) (w : UMat d) :
    lnorm (lconj w v - v) = lnorm (lconj w Y - Y) := by
  have e1 : (cj w - 1) * colMat v = colMat (lconj w v - v) := by
    rw [Matrix.sub_mul, Matrix.one_mul, cj_col]
    rfl
  have e2 : (cj w - 1) * colMat Y = colMat (lconj w Y - Y) := by
    rw [Matrix.sub_mul, Matrix.one_mul, cj_col]
    rfl
  rw [lnorm, lnorm, lsq_eq_fsq, lsq_eq_fsq, ← fsq_col, ← fsq_col, ← e1, ← e2, fsq_mul_col_congr _ h]

/-- `m ↦ (m + w m w) / 2`, the projection onto the matrices that `w` leaves alone. -/
def keep (w : UMat d) : Matrix (Vx d) (Vx d) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + cj w)

theorem keep_sub (w : UMat d) (X : κ → Mat d) :
    keep w * colMat X - colMat X = ((1 / 2 : ℝ) : ℂ) • colMat (lconj w X - X) := by
  have e : colMat (lconj w X - X) = colMat (lconj w X) - colMat X := rfl
  rw [keep, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, cj_col, e]
  ext p i
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

/-! ### The list with the errors removed -/

/-- The matrix `T` applied to all members of a list. -/
def app (T : Matrix (Vx d) (Vx d) ℂ) (X : κ → Mat d) : κ → Mat d := fun i => Matrix.of fun x y => (T * colMat X) (x, y) i

theorem vecM_app (T : Matrix (Vx d) (Vx d) ℂ) (X : κ → Mat d) (i : κ) : vecM (app T X i) = T * vecM (X i) := rfl

variable {N : ℕ}

theorem lavg_apply (X : Fin N → κ → Mat d) (e : Fin N) (q : κ) :
    lavg X (e, q) = (((√(Fintype.card (Fin N) : ℝ))⁻¹ : ℝ) : ℂ) • X e q :=
  rsmul_eq ((√(Fintype.card (Fin N) : ℝ))⁻¹) (X e q)

theorem fsq_lavg_mul (X : Fin N → κ → Mat d) (e : Fin N) (q : κ) (B : Mat d) :
    fsq (lavg X (e, q) * B) = (N : ℝ)⁻¹ * fsq (X e q * B) := by
  rw [lavg_apply, Matrix.smul_mul, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_card_sq,
    Fintype.card_fin]

theorem fsq_mul_lavg (M : Matrix (Vx d) (Vx d) ℂ) (X : Fin N → κ → Mat d) (e : Fin N) (q : κ) :
    fsq (M * vecM (lavg X (e, q))) = (N : ℝ)⁻¹ * fsq (M * vecM (X e q)) := by
  have h : vecM (lavg X (e, q)) = (((√(Fintype.card (Fin N) : ℝ))⁻¹ : ℝ) : ℂ) • vecM (X e q) := by
    rw [lavg_apply]
    rfl
  rw [h, Matrix.mul_smul, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_card_sq, Fintype.card_fin]

/-- The products `y x p`, with `p` in a good row that ends with `h`. -/
def rows (N : ℕ) (a : ι → ℝ) (h : ι) : Finset (Fin N × (((ι × ι) × ι) × ((ι × ι) × ι))) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ low a h)

/-! ### Step 2. The switches cut `N` times finer -/

/-- In `H` itself, the good rows have at least `5/8` of the weight. -/
theorem weight_hidden (hv : IsOrth v a) (hN : 0 < N) (x : Fin N → UMat d) :
    5 / 8 * (d : ℝ) ≤ ∑ h, ∑ q ∈ rows N a h, fsq (hidden x v q * v h) := by
  refine (five_eighths_le hv).trans_eq (Finset.sum_congr rfl fun h _ => ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : ∀ e y p, fsq (hidden x v (e, (y, p)) * v h)
      = (N : ℝ)⁻¹ * fsq (cube v y * ((x e : Mat d) * (cube v p * v h))) := fun e y p => by
    have h2 : around1 (x e : Mat d) v (y, p) * v h = cube v y * ((x e : Mat d) * (cube v p * v h)) := by
      show cube v y * (x e : Mat d) * cube v p * v h = _
      simp only [Matrix.mul_assoc]
    rw [hidden, fsq_lavg_mul, h2]
  have h3 : ∀ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h)
      = (N : ℝ)⁻¹ * ∑ p ∈ low a h, fsq (cube v p * v h) := fun e => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [h1]
    rw [← Finset.mul_sum, sum_fsq_mul_list (full_cube hv.full).1, fsq_iso_mul (coe_conjTranspose_mul (x e))]
  have h4 : ∑ q ∈ rows N a h, fsq (hidden x v q * v h)
      = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h) := by
    rw [rows, Finset.sum_product]
    exact Finset.sum_congr rfl fun e _ =>
      Finset.sum_product Finset.univ (low a h) fun q => fsq (hidden x v (e, q) * v h)
  calc ∑ p ∈ low a h, fsq (cube v p * v h)
      = ∑ _e : Fin N, (N : ℝ)⁻¹ * ∑ p ∈ low a h, fsq (cube v p * v h) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hN0]
    _ = ∑ e, ∑ y, ∑ p ∈ low a h, fsq (hidden x v (e, (y, p)) * v h) :=
        Finset.sum_congr rfl fun e _ => (h3 e).symm
    _ = ∑ q ∈ rows N a h, fsq (hidden x v q * v h) := h4.symm

end

end LocallyIndicableNonsofic.Hotel
