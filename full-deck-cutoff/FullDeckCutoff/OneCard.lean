/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FullDeckCutoff.Core
public import FullDeckCutoff.ProductBasis

/-!
# One card on a network and on a product of networks

* `lapMatrix w`: the Laplacian as a matrix; `cardHeat w t = exp (-t Δ)`: the heat kernel of one card.
* `heat_abs_le`: on functions with mean zero, `cardHeat w t` is at most `exp (-t g)`, where `g` is a lower bound for
  the nonzero eigenvalues.
* `cardHeat_product`: the heat kernel of a product is the product of the heat kernels.
* `cardHeat_product_ge`: after the time `log (2 n ℓ) / g` every entry of the heat kernel of a product of at most `n`
  factors on at most `ℓ` places is at least half of the uniform value.
-/

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

namespace FullDeckCutoff

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The Laplacian as a matrix -/

/-- The Laplacian as a matrix. -/
def lapMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y => (if x = y then ∑ z, w x z else 0) - w x y

lemma lapMatrix_mulVec (w : V → V → ℝ) (f : V → ℝ) (x : V) :
    (lapMatrix w *ᵥ f) x = ∑ y, w x y * (f x - f y) := by
  simp only [mulVec, dotProduct, lapMatrix, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub, Finset.sum_mul]

lemma lapMatrix_mulVec_eq (w : V → V → ℝ) (f : V → ℝ) : lapMatrix w *ᵥ f = laplacian w f := by
  ext x; exact lapMatrix_mulVec w f x

lemma lapMatrix_isSymm {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) : (lapMatrix w).IsSymm := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · rfl
  · simp [lapMatrix, Matrix.transpose_apply, h, h.symm, hw x y]

lemma lapMatrix_energy {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (f : V → ℝ) :
    f ⬝ᵥ (lapMatrix w *ᵥ f) = (1 / 2) * ∑ x, ∑ y, w x y * (f x - f y) ^ 2 := by
  have h1 : f ⬝ᵥ (lapMatrix w *ᵥ f) = ∑ x, ∑ y, w x y * (f x * (f x - f y)) := by
    simp only [dotProduct, lapMatrix_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h2 : f ⬝ᵥ (lapMatrix w *ᵥ f) = ∑ x, ∑ y, w x y * (f y * (f y - f x)) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hw y x]
  have h3 : f ⬝ᵥ (lapMatrix w *ᵥ f) + f ⬝ᵥ (lapMatrix w *ᵥ f) =
      ∑ x, ∑ y, w x y * (f x - f y) ^ 2 := by
    conv_lhs => rw [h1]
    rw [show (∑ x, ∑ y, w x y * (f x * (f x - f y))) + ∑ x, ∑ y, w x y * (f x * (f x - f y)) =
      (∑ x, ∑ y, w x y * (f x * (f x - f y))) + ∑ x, ∑ y, w x y * (f y * (f y - f x)) from by
        rw [← h1, ← h2], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  linarith

/-- A harmonic function on a connected network is constant. -/
lemma IsNetwork.const_of_lap_eq_zero {w : V → V → ℝ} (hw : IsNetwork w) {f : V → ℝ}
    (hf : lapMatrix w *ᵥ f = 0) (x y : V) : f x = f y := by
  have h0 : ∑ x, ∑ y, w x y * (f x - f y) ^ 2 = 0 := by
    have h := lapMatrix_energy hw.symm f
    rw [hf, dotProduct_zero] at h
    linarith
  have hterm : ∀ x y, w x y * (f x - f y) ^ 2 = 0 := by
    intro x y
    have hnn : ∀ x y, 0 ≤ w x y * (f x - f y) ^ 2 := fun x y =>
      mul_nonneg (hw.nonneg x y) (sq_nonneg _)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hnn x y).1 h0 x (Finset.mem_univ x)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).1 h1 y (Finset.mem_univ y)
  have hadj : ∀ x y, (SimpleGraph.fromRel fun x y => 0 < w x y).Adj x y → f x = f y := by
    intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    have hpos : 0 < w x y := h.2.elim id fun h' => by rw [hw.symm]; exact h'
    have h2 := (mul_eq_zero.1 (hterm x y)).resolve_left hpos.ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2)
  obtain ⟨p⟩ := hw.connected.preconnected x y
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

lemma lapMatrix_mulVec_const (w : V → V → ℝ) (c : ℝ) : lapMatrix w *ᵥ (fun _ => c) = 0 := by
  ext x; rw [lapMatrix_mulVec]; simp

/-! ### The spectral gap -/

/-- `g` is a lower bound for the nonzero eigenvalues of the Laplacian. -/
def GapAtLeast (w : V → V → ℝ) (g : ℝ) : Prop :=
  ∀ (f : V → ℝ) (μ : ℝ), f ≠ 0 → lapMatrix w *ᵥ f = μ • f → μ ≠ 0 → g ≤ μ

lemma eigenvalue_nonneg {w : V → V → ℝ} (hs : ∀ x y, w x y = w y x) (hn : ∀ x y, 0 ≤ w x y)
    {f : V → ℝ} {μ : ℝ} (hf : f ≠ 0) (h : lapMatrix w *ᵥ f = μ • f) : 0 ≤ μ := by
  have h1 : 0 ≤ f ⬝ᵥ (lapMatrix w *ᵥ f) := by
    rw [lapMatrix_energy hs]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hn x y) (sq_nonneg _))
  rw [h, dotProduct_smul, smul_eq_mul] at h1
  have h2 : 0 < f ⬝ᵥ f := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun y _ => mul_self_nonneg _) ⟨x, Finset.mem_univ x, by
      have : f x ≠ 0 := hx
      exact mul_self_pos.2 this⟩
  exact nonneg_of_mul_nonneg_left h1 h2

lemma hasEigenvalue_iff (w : V → V → ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (laplacian w) μ ↔ ∃ f : V → ℝ, f ≠ 0 ∧ lapMatrix w *ᵥ f = μ • f := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    exact ⟨f, hf.2, by rw [lapMatrix_mulVec_eq]; exact hf.apply_eq_smul⟩
  · rintro ⟨f, hf, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := f) ⟨Module.End.mem_eigenspace_iff.2 (by rw [← lapMatrix_mulVec_eq]; exact h), hf⟩

lemma gapAtLeast_spectralGap {w : V → V → ℝ} (hs : ∀ x y, w x y = w y x) (hn : ∀ x y, 0 ≤ w x y) :
    GapAtLeast w (spectralGap w) := by
  intro f μ hf h hμ
  refine csInf_le ⟨0, ?_⟩ ⟨hμ, (hasEigenvalue_iff w μ).2 ⟨f, hf, h⟩⟩
  rintro ν ⟨-, hν⟩
  obtain ⟨f', hf', h'⟩ := (hasEigenvalue_iff w ν).1 hν
  exact eigenvalue_nonneg hs hn hf' h'

/-- On a connected network with at least two places the gap is attained and positive. -/
lemma IsNetwork.exists_gap_eigenfunction {w : V → V → ℝ} (hw : IsNetwork w)
    (hV : 2 ≤ Fintype.card V) :
    0 < spectralGap w ∧ ∃ f : V → ℝ, f ≠ 0 ∧ lapMatrix w *ᵥ f = spectralGap w • f := by
  classical
  obtain ⟨n, e, μ, he, hes⟩ := exists_eigenFamily_top (lapMatrix_isSymm hw.symm)
  have hne : ∀ j, e j ≠ 0 := fun j h0 => by
    have h := he.orth j j
    rw [h0, dotProduct_zero, if_pos rfl] at h
    exact zero_ne_one h
  -- some eigenvalue is not zero, because not every function is constant
  have hex : ∃ j, μ j ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    have hc : ∀ j, e j x = e j y := fun j =>
      hw.const_of_lap_eq_zero (by rw [he.eig, hall j, zero_smul]) x y
    have h1 := sum_mul_eq_ite he.orth hes x y
    have h2 := sum_mul_eq_ite he.orth hes y y
    rw [if_neg hxy] at h1
    rw [if_pos rfl] at h2
    have h3 : ∑ j, e j x * e j y = ∑ j, e j y * e j y :=
      Finset.sum_congr rfl fun j _ => by rw [hc j]
    rw [h1, h2] at h3
    exact zero_ne_one h3
  set S : Set ℝ := {ν : ℝ | ν ≠ 0 ∧ Module.End.HasEigenvalue (laplacian w) ν} with hS
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨μ j, hj, (hasEigenvalue_iff w _).2 ⟨e j, hne j, he.eig j⟩⟩
  have hSfin : S.Finite :=
    (Module.End.finite_hasEigenvalue (laplacian w)).subset fun ν hν => hν.2
  have hmem : spectralGap w ∈ S := hSfin.isClosed.csInf_mem hSne hSfin.bddBelow
  obtain ⟨f, hf, h⟩ := (hasEigenvalue_iff w _).1 hmem.2
  exact ⟨lt_of_le_of_ne (eigenvalue_nonneg hw.symm hw.nonneg hf h) (Ne.symm hmem.1), f, hf, h⟩

/-! ### The heat kernel of one card -/

/-- The heat kernel of one card, `exp (-t Δ)`. -/
def cardHeat (w : V → V → ℝ) (t : ℝ) : Matrix V V ℝ := NormedSpace.exp (-t • lapMatrix w)

lemma cardHeat_isSymm {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (t : ℝ) :
    (cardHeat w t).IsSymm := ((lapMatrix_isSymm hw).smul (-t)).exp

lemma cardHeat_add (w : V → V → ℝ) (s t : ℝ) :
    cardHeat w (s + t) = cardHeat w s * cardHeat w t := by
  rw [cardHeat, cardHeat, cardHeat, neg_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

lemma cardHeat_mulVec_eig {w : V → V → ℝ} {f : V → ℝ} {μ : ℝ} (h : lapMatrix w *ᵥ f = μ • f)
    (t : ℝ) : cardHeat w t *ᵥ f = Real.exp (-t * μ) • f := by
  refine exp_mulVec_of_eig ?_
  rw [Matrix.smul_mulVec, h, smul_smul]

lemma sum_cardHeat (w : V → V → ℝ) (t : ℝ) (x : V) : ∑ y, cardHeat w t x y = 1 := by
  have h1 : lapMatrix w *ᵥ (fun _ => (1 : ℝ)) = (0 : ℝ) • fun _ => (1 : ℝ) := by
    rw [lapMatrix_mulVec_const, zero_smul]
  have h2 := congrFun (cardHeat_mulVec_eig h1 t) x
  simpa [mulVec, dotProduct] using h2

/-- The heat kernel in terms of eigenvectors. -/
lemma exp_apply_eq_sum {A : Matrix V V ℝ} {J : Type*} [Fintype J] [DecidableEq J] {e : J → V → ℝ}
    {μ : J → ℝ} (h : IsEigenFamily A e μ) (hs : ∀ f, f ∈ Submodule.span ℝ (Set.range e)) (x y : V) :
    NormedSpace.exp A x y = ∑ j, Real.exp (μ j) * (e j x * e j y) := by
  have h1 : NormedSpace.exp A x y = (NormedSpace.exp A *ᵥ Pi.single y 1) x := by
    rw [mulVec_single_one, Matrix.col_apply]
  rw [h1, eq_sum_of_mem_span h.orth (hs (Pi.single y 1)), mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, exp_mulVec_of_eig (h.eig j)]
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one]
  ring

/-- Adding a multiple of the identity multiplies the exponential by a number. -/
lemma exp_eq_smul_exp_add (A : Matrix V V ℝ) (c : ℝ) :
    NormedSpace.exp A = Real.exp (-c) • NormedSpace.exp (A + c • (1 : Matrix V V ℝ)) := by
  have h1 : A = (A + c • (1 : Matrix V V ℝ)) + (-c) • (1 : Matrix V V ℝ) := by
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  have h2 : NormedSpace.exp ((-c) • (1 : Matrix V V ℝ)) = Real.exp (-c) • (1 : Matrix V V ℝ) := by
    ext a b
    have h3 : ((-c) • (1 : Matrix V V ℝ)) *ᵥ Pi.single b 1 = (-c) • Pi.single b (1 : ℝ) := by
      rw [Matrix.smul_mulVec, one_mulVec]
    have h4 := congrFun (exp_mulVec_of_eig h3) a
    rw [mulVec_single_one, Matrix.col_apply] at h4
    rw [h4]
    simp [Matrix.one_apply, Pi.single_apply]
  conv_lhs => rw [h1]
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), h2, mul_smul_comm,
    mul_one]

open scoped Matrix.Norms.Operator in
/-- The entries of the exponential of a matrix with nonnegative entries off the diagonal are nonnegative. -/
lemma exp_nonneg_of_offDiag {A : Matrix V V ℝ} (hA : ∀ x y, x ≠ y → 0 ≤ A x y) (x y : V) :
    0 ≤ NormedSpace.exp A x y := by
  set c : ℝ := ∑ z, |A z z| with hc
  have hB : ∀ x y, 0 ≤ (A + c • (1 : Matrix V V ℝ)) x y := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · have h1 : |A x x| ≤ c :=
        Finset.single_le_sum (f := fun z => |A z z|) (fun z _ => abs_nonneg _) (Finset.mem_univ x)
      have h2 := neg_abs_le (A x x)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · simpa [hxy] using hA x y hxy
  have hpow : ∀ n : ℕ, ∀ x y, 0 ≤ ((A + c • (1 : Matrix V V ℝ)) ^ n) x y := by
    intro n
    induction n with
    | zero => intro x y; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hB z y)
  have hexpB : 0 ≤ NormedSpace.exp (A + c • (1 : Matrix V V ℝ)) x y := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A + c • (1 : Matrix V V ℝ))
    have h2 := h1.map (Matrix.entryAddMonoidHom ℝ x y) (continuous_id.matrix_elem x y)
    refine h2.nonneg fun n => ?_
    simp only [Function.comp_apply, Matrix.entryAddMonoidHom_apply, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hpow n x y)
  rw [exp_eq_smul_exp_add A c, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexpB

lemma cardHeat_nonneg {w : V → V → ℝ} (hw : ∀ x y, 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    0 ≤ cardHeat w t x y := by
  refine exp_nonneg_of_offDiag (fun x y hxy => ?_) x y
  simp only [lapMatrix, Matrix.smul_apply, Matrix.of_apply, if_neg hxy, smul_eq_mul, zero_sub,
    neg_mul_neg]
  exact mul_nonneg ht (hw x y)

/-- On functions with mean zero the heat kernel contracts at the rate of the gap. -/
lemma heat_abs_le {w : V → V → ℝ} (hw : IsNetwork w) {g : ℝ} (hg : GapAtLeast w g) {t : ℝ}
    (ht : 0 ≤ t) {f : V → ℝ} (hf : ∑ x, f x = 0) (x : V) :
    |(cardHeat w t *ᵥ f) x| ≤ Real.exp (-t * g) * √(f ⬝ᵥ f) := by
  classical
  obtain ⟨n, e, μ, he, hes⟩ := exists_eigenFamily_top (lapMatrix_isSymm hw.symm)
  have hne : ∀ j, e j ≠ 0 := fun j h0 => by
    have h := he.orth j j
    rw [h0, dotProduct_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hterm : ∀ j, |Real.exp (-t * μ j) * (e j ⬝ᵥ f) * e j x| ≤
      Real.exp (-t * g) * (|e j ⬝ᵥ f| * |e j x|) := by
    intro j
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
    by_cases hj : μ j = 0
    · have h0 : e j ⬝ᵥ f = 0 := by
        have hc := hw.const_of_lap_eq_zero (f := e j) (by rw [he.eig, hj, zero_smul])
        have h1 : e j ⬝ᵥ f = e j x * ∑ y, f y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [hc y x]
        rw [h1, hf, mul_zero]
      simp [h0]
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h1 := hg (e j) (μ j) (hne j) (he.eig j) hj
      nlinarith
  have hexp : (cardHeat w t *ᵥ f) x = ∑ j, Real.exp (-t * μ j) * (e j ⬝ᵥ f) * e j x := by
    conv_lhs => rw [eq_sum_of_mem_span he.orth (hes f)]
    rw [mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, cardHeat_mulVec_eig (he.eig j)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hCS : ∑ j, |e j ⬝ᵥ f| * |e j x| ≤ √(f ⬝ᵥ f) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |e j ⬝ᵥ f|) (fun j => |e j x|)
    have h2 : ∑ j, |e j x| ^ 2 = 1 := by
      have h3 := sum_mul_eq_ite he.orth hes x x
      rw [if_pos rfl] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
    rw [h2, mul_one] at h1
    refine h1.trans (le_of_eq ?_)
    rw [dotProduct_self_eq_sum_sq he.orth (hes f)]
    exact Finset.sum_congr rfl fun j _ => sq_abs _
  calc |(cardHeat w t *ᵥ f) x| ≤ ∑ j, |Real.exp (-t * μ j) * (e j ⬝ᵥ f) * e j x| := by
        rw [hexp]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, Real.exp (-t * g) * (|e j ⬝ᵥ f| * |e j x|) := Finset.sum_le_sum fun j _ => hterm j
    _ = Real.exp (-t * g) * ∑ j, |e j ⬝ᵥ f| * |e j x| := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-t * g) * √(f ⬝ᵥ f) := mul_le_mul_of_nonneg_left hCS (Real.exp_pos _).le

/-- Every entry of the heat kernel is close to the uniform value. -/
lemma cardHeat_sub_le {w : V → V → ℝ} (hw : IsNetwork w) {g : ℝ} (hg : GapAtLeast w g) {t : ℝ}
    (ht : 0 ≤ t) (x y : V) :
    |cardHeat w t x y - (Fintype.card V : ℝ)⁻¹| ≤ Real.exp (-t * g) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by
    have : Nonempty V := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  set c : ℝ := (Fintype.card V : ℝ)⁻¹ with hc
  have hsum : ∑ _z : V, c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, mul_inv_cancel₀ hN]
  set f : V → ℝ := Pi.single y 1 - fun _ => c with hf
  have hf0 : ∑ z, f z = 0 := by
    simp only [hf, Pi.sub_apply, Finset.sum_sub_distrib, hsum]
    simp
  have hff : f ⬝ᵥ f ≤ 1 := by
    have h1 : f ⬝ᵥ f = 1 - c := by
      have h2 : ∀ z, f z * f z = (Pi.single y (1 : ℝ) : V → ℝ) z - 2 * c * (Pi.single y (1 : ℝ) : V → ℝ) z
          + c * c := by
        intro z
        simp only [hf, Pi.sub_apply, Pi.single_apply]
        split_ifs <;> ring
      simp only [dotProduct, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      simp; ring
    have h3 : 0 ≤ c := by positivity
    linarith
  have hval : (cardHeat w t *ᵥ f) x = cardHeat w t x y - c := by
    rw [hf, mulVec_sub, Pi.sub_apply]
    congr 1
    · rw [mulVec_single_one, Matrix.col_apply]
    · simp only [mulVec, dotProduct, ← Finset.sum_mul, sum_cardHeat, one_mul]
  rw [← hval]
  refine (heat_abs_le hw hg ht hf0 x).trans ?_
  have h4 : √(f ⬝ᵥ f) ≤ 1 := by rw [Real.sqrt_le_one]; exact hff
  exact mul_le_of_le_one_right (Real.exp_pos _).le h4

/-! ### Products -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (W i)] {w : ∀ i, W i → W i → ℝ}

lemma lapMatrix_productRates (w : ∀ i, W i → W i → ℝ) :
    lapMatrix (productRates w) = piSum fun i => lapMatrix (w i) := by
  ext x y
  have h1 : ∑ z, productRates w x z = ∑ i, ∑ z, w i (x i) z := by
    simp only [productRates]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_ite_agree x i fun z => w i (x i) (z i)]
    simp
  simp only [lapMatrix, piSum, Matrix.of_apply, h1]
  rcases eq_or_ne x y with rfl | hxy
  · simp [productRates, Finset.sum_sub_distrib]
  · rw [if_neg hxy, zero_sub, productRates, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h2 h3
    · exact absurd (funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · exact h3
        · exact h2 j hj) hxy
    · ring
    · ring

lemma cardHeat_product (hw : ∀ i, IsNetwork (w i)) (t : ℝ) (x y : ∀ i, W i) :
    cardHeat (productRates w) t x y = ∏ i, cardHeat (w i) t (x i) (y i) := by
  choose n e μ he hes using fun i =>
    exists_eigenFamily_top ((lapMatrix_isSymm (hw i).symm).smul (-t))
  have hsum : -t • lapMatrix (productRates w) = piSum fun i => -t • lapMatrix (w i) := by
    rw [lapMatrix_productRates]
    ext a b
    simp only [piSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [cardHeat, hsum, exp_apply_eq_sum (isEigenFamily_piFun he) (piFun_span he hes)]
  simp only [cardHeat]
  rw [Finset.prod_congr rfl fun i _ => exp_apply_eq_sum (he i) (hes i) (x i) (y i),
    Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Real.exp_sum, piFun, piFun]

/-- After the time `t` with `ℓ exp (-t g) ≤ 1 / (2 n)` every entry of the heat kernel of a product of at most `n`
factors is at least half of the uniform value. -/
lemma cardHeat_product_ge (hw : ∀ i, IsNetwork (w i)) {g : ℝ} (hg : ∀ i, GapAtLeast (w i) g)
    {n : ℕ} (hn : Fintype.card ι ≤ n) (hn0 : 0 < n) {ℓ : ℝ} (hℓ : ∀ i, (Fintype.card (W i) : ℝ) ≤ ℓ)
    {t : ℝ} (ht : 0 ≤ t) (htg : ℓ * Real.exp (-t * g) ≤ 1 / (2 * n)) (x y : ∀ i, W i) :
    1 / (2 * (Fintype.card (∀ i, W i) : ℝ)) ≤ cardHeat (productRates w) t x y := by
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcard : ∀ i, 0 < (Fintype.card (W i) : ℝ) := fun i => by
    have : Nonempty (W i) := ⟨x i⟩
    exact_mod_cast Fintype.card_pos
  have hone : (1 : ℝ) / (2 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith
  have hfac : ∀ i, (Fintype.card (W i) : ℝ)⁻¹ * (1 - 1 / (2 * n)) ≤
      cardHeat (w i) t (x i) (y i) := by
    intro i
    have h1 := (abs_le.1 (cardHeat_sub_le (hw i) (hg i) ht (x i) (y i))).1
    have h2 : (Fintype.card (W i) : ℝ)⁻¹ * (1 / (2 * n)) ≥ Real.exp (-t * g) := by
      rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (hcard i), mul_comm]
      exact (mul_le_mul_of_nonneg_right (hℓ i) (Real.exp_pos _).le).trans htg
    rw [mul_sub, mul_one]
    linarith
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * n)) ^ Fintype.card ι := by
    have h1 := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith) (Fintype.card ι)
    have h2 : (Fintype.card ι : ℝ) * (1 / (2 * n)) ≤ 1 / 2 := by
      have h3 : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
      calc (Fintype.card ι : ℝ) * (1 / (2 * n)) ≤ n * (1 / (2 * n)) := by gcongr
        _ = 1 / 2 := by field_simp
    rw [← sub_eq_add_neg] at h1
    linarith
  rw [cardHeat_product hw]
  calc 1 / (2 * (Fintype.card (∀ i, W i) : ℝ))
      = (∏ i, (Fintype.card (W i) : ℝ)⁻¹) * (1 / 2) := by
        rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib, one_div, mul_inv, mul_comm,
          one_div]
    _ ≤ (∏ i, (Fintype.card (W i) : ℝ)⁻¹) * (1 - 1 / (2 * n)) ^ Fintype.card ι := by
        refine mul_le_mul_of_nonneg_left hbern (Finset.prod_nonneg fun i _ => ?_)
        exact (inv_pos.2 (hcard i)).le
    _ = ∏ i, (Fintype.card (W i) : ℝ)⁻¹ * (1 - 1 / (2 * n)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, cardHeat (w i) t (x i) (y i) :=
        Finset.prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.2 (hcard i)).le (by linarith))
          fun i _ => hfac i

/-- The rates of a product are symmetric and not negative. -/
lemma productRates_symm (hw : ∀ i, IsNetwork (w i)) (x y : ∀ i, W i) :
    productRates w x y = productRates w y x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hw i).symm (x i) (y i)]
  refine if_congr ?_ rfl rfl
  exact forall_congr' fun j => imp_congr_right fun _ => eq_comm

lemma productRates_nonneg (hw : ∀ i, IsNetwork (w i)) (x y : ∀ i, W i) :
    0 ≤ productRates w x y :=
  Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact (hw i).nonneg _ _
    · exact le_rfl

/-- Every nonzero eigenvalue of a factor is an eigenvalue of the product. -/
lemma gapAtLeast_factor [∀ i, Nonempty (W i)] {g : ℝ} (hg : GapAtLeast (productRates w) g) (i : ι) :
    GapAtLeast (w i) g := by
  intro f μ hf h hμ
  refine hg (fun x => f (x i)) μ ?_ ?_ hμ
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
    refine Function.ne_iff.2 ⟨Function.update (fun j => Classical.arbitrary (W j)) i a, ?_⟩
    simpa using ha
  · rw [lapMatrix_productRates]
    ext x
    rw [piSum_mulVec, Finset.sum_eq_single i]
    · have h1 := congrFun h (x i)
      simpa [mulVec, dotProduct] using h1
    · intro j _ hj
      have h1 : ∀ z, f (Function.update x j z i) = f (x i) := fun z => by
        rw [Function.update_of_ne hj.symm]
      simp only [h1, ← Finset.sum_mul]
      have h2 := congrFun (lapMatrix_mulVec_const (w j) 1) (x j)
      have h3 : ∑ z, lapMatrix (w j) (x j) z = 0 := by simpa [mulVec, dotProduct] using h2
      rw [h3, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ i) h1

end Product

end

end FullDeckCutoff
