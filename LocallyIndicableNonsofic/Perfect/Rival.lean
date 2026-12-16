/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Lists
public import LocallyIndicableNonsofic.Perfect.Vary
public import Mathlib

/-!
# The two rivals of an approximate representation

Let `φ` be an approximate representation of a group with a central element `c`, and `|ζ| = 1`.  In a basis of eigenvectors of the
real part of `ζ • φ c` give larger weights to larger eigenvalues, or the opposite.  As `c` is central, the real part of
`ζ • φ c` nearly commutes with all `φ g`.  So by `Weight.lean` both choices give approximate representations: the rivals of `φ`
(`exists_rivals`).

`norm_trace_sq_le` is the Cauchy--Schwarz inequality for the trace, and `exists_fin_model` renames the basis.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

open Matrix Lamps
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem norm_trace_sq_le (x : Matrix n n ℂ) : ‖trace x‖ ^ 2 ≤ Fintype.card n * fsq x := by
  have h1 : ‖trace x‖ ≤ ∑ i, ‖x i i‖ := norm_sum_le _ _
  calc ‖trace x‖ ^ 2 ≤ (∑ i, ‖x i i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ Fintype.card n * ∑ i, ‖x i i‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i i‖)
    _ ≤ Fintype.card n * fsq x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun j => ‖x i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
          (Nat.cast_nonneg _)

theorem norm_entry_le (U : unitaryGroup n ℂ) (a b : n) : ‖(U : Matrix n n ℂ) a b‖ ≤ 1 := by
  have h1 := Finset.single_le_sum (f := fun i => ‖(U : Matrix n n ℂ) i b‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ a)
  rw [col_sum U b] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

/-! ### Another basis -/

section conj

variable (W : unitaryGroup n ℂ)

theorem fsq_conj (X : Matrix n n ℂ) : fsq ((W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)) = fsq X := by
  rw [fsq_mul_coiso (unit_right W), fsq_star_mul]

theorem trace_conj (X : Matrix n n ℂ) : trace ((W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, unit_right, Matrix.one_mul]

theorem conj_mul (X Y : Matrix n n ℂ) : (W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ)
    * ((W : Matrix n n ℂ)ᴴ * Y * (W : Matrix n n ℂ)) = (W : Matrix n n ℂ)ᴴ * (X * Y) * (W : Matrix n n ℂ) := by
  calc (W : Matrix n n ℂ)ᴴ * X * (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * Y * (W : Matrix n n ℂ))
      = (W : Matrix n n ℂ)ᴴ * X * ((W : Matrix n n ℂ) * (W : Matrix n n ℂ)ᴴ) * Y * (W : Matrix n n ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [unit_right, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

theorem part_conj (ζ : ℂ) (C : Matrix n n ℂ) : part ζ ((W : Matrix n n ℂ)ᴴ * C * (W : Matrix n n ℂ))
    = (W : Matrix n n ℂ)ᴴ * part ζ C * (W : Matrix n n ℂ) := by
  have h1 : ((W : Matrix n n ℂ)ᴴ * C * (W : Matrix n n ℂ))ᴴ = (W : Matrix n n ℂ)ᴴ * Cᴴ * (W : Matrix n n ℂ) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [part, part, h1]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

end conj

/-! ### Commutators -/

theorem fsq_part_comm {ζ : ℂ} (hζ : ‖ζ‖ = 1) (C U : unitaryGroup n ℂ) :
    fsq (part ζ (C : Matrix n n ℂ) * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * part ζ (C : Matrix n n ℂ))
      ≤ fsq ((C : Matrix n n ℂ) * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * (C : Matrix n n ℂ)) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (C : Matrix n n ℂ) * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * (C : Matrix n n ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (C : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * (C : Matrix n n ℂ)ᴴ :=
    ⟨_, rfl⟩
  have e1 : part ζ (C : Matrix n n ℂ) * (U : Matrix n n ℂ) - (U : Matrix n n ℂ) * part ζ (C : Matrix n n ℂ)
      = ((1 / 2 : ℝ) : ℂ) • (ζ • X + star ζ • Y) := by
    rw [hX, hY, part]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add]
    abel
  have e2 : Y = (C : Matrix n n ℂ)ᴴ * (((U : Matrix n n ℂ) * (C : Matrix n n ℂ)
      - (C : Matrix n n ℂ) * (U : Matrix n n ℂ)) * (C : Matrix n n ℂ)ᴴ) := by
    rw [hY, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc (U : Matrix n n ℂ), unit_right, Matrix.mul_one,
      Matrix.mul_assoc (C : Matrix n n ℂ), ← Matrix.mul_assoc (C : Matrix n n ℂ)ᴴ (C : Matrix n n ℂ), unit_left,
      Matrix.one_mul]
  have h1 : fsq Y = fsq X := by
    rw [e2, fsq_star_mul, fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact unit_left C), hX, fsq_sub_comm]
  rw [← hX, e1, fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 := fsq_add_le (ζ • X) (star ζ • Y)
  rw [fsq_smul, fsq_smul, norm_star, hζ, h1] at h2
  linarith

variable {G : Type} [Group G]

theorem fsq_comm_le (φ : G → unitaryGroup n ℂ) {c g : G} (hc : c * g = g * c) {s : ℝ} (h1 : fsq (err φ c g) ≤ s)
    (h2 : fsq (err φ g c) ≤ s) : fsq ((φ c : Matrix n n ℂ) * (φ g : Matrix n n ℂ)
      - (φ g : Matrix n n ℂ) * (φ c : Matrix n n ℂ)) ≤ 4 * s := by
  have e : (φ c : Matrix n n ℂ) * (φ g : Matrix n n ℂ) - (φ g : Matrix n n ℂ) * (φ c : Matrix n n ℂ)
      = err φ g c - err φ c g := by
    rw [err, err, hc]
    abel
  rw [e]
  refine (fsq_sub_le _ _).trans ?_
  linarith

/-! ### The rivals -/

/-- **The two rivals.**  `κ` are the eigenvalues of the real part of `ζ • φ c`, and `E` the diagonal entries of `φ c`
in the basis of its eigenvectors. -/
theorem exists_rivals (φ : G → unitaryGroup n ℂ) (hn : 0 < Fintype.card n) {c : G} (hc : ∀ g, c * g = g * c)
    {F F' : Finset G} (hcF : c ∈ F') (hF : F ⊆ F') (hFF : ∀ g ∈ F, ∀ g' ∈ F, g * g' ∈ F') {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hφ : ∀ a ∈ F', ∀ b ∈ F', fsq (err φ a b) ≤ (r / 32) ^ 2 * Fintype.card n) {L : ℕ}
    (hL4 : 4 ≤ L) (hL : 16 / r ≤ L) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ (κ : n → ℝ) (E : n → ℂ), (∀ a, |κ a| ≤ 1) ∧ (∀ a, ‖E a‖ ≤ 1) ∧ ∑ a, E a = trace (φ c : Matrix n n ℂ) ∧
      ∑ a, (κ a : ℂ) * E a = trace (part ζ (φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ)) ∧
      ∑ a, (κ a : ℂ) = trace (part ζ (φ c : Matrix n n ℂ)) ∧
      ∀ b : Bool, ∃ ψ : G → unitaryGroup (Lev (hgt κ L b)) ℂ,
        (∀ g ∈ F, ∀ g' ∈ F, fsq (err ψ g g') ≤ 52 * (r * Fintype.card (Lev (hgt κ L b)))) ∧
        ‖trace (ψ c : Matrix (Lev (hgt κ L b)) (Lev (hgt κ L b)) ℂ) - ∑ a, (hgt κ L b a : ℂ) * E a‖ ^ 2
          ≤ 3 * r * (Fintype.card (Lev (hgt κ L b)) : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card n := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact Nat.cast_pos.2 hn
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  rw [← hN] at hφ
  -- the basis of eigenvectors
  obtain ⟨W, κ, hW⟩ := exists_diag (part_herm ζ (φ c : Matrix n n ℂ))
  obtain ⟨φ', hφ'⟩ : ∃ φ' : G → unitaryGroup n ℂ, φ' = fun g => W⁻¹ * φ g * W := ⟨_, rfl⟩
  have hco : ∀ g, (φ' g : Matrix n n ℂ) = (W : Matrix n n ℂ)ᴴ * (φ g : Matrix n n ℂ) * (W : Matrix n n ℂ) := by
    intro g
    rw [hφ']
    rfl
  have herr : ∀ a b, fsq (err φ' a b) = fsq (err φ a b) := fun a b => by
    have e : err φ' a b = (W : Matrix n n ℂ)ᴴ * err φ a b * (W : Matrix n n ℂ) := by
      rw [err, err, hco, hco, hco, conj_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [e, fsq_conj]
  have hD : part ζ (φ' c : Matrix n n ℂ) = diagonal fun a => (κ a : ℂ) := by
    rw [hco, part_conj, Matrix.mul_assoc, hW, ← Matrix.mul_assoc, unit_left, Matrix.one_mul]
  have hE : ∀ a, ‖(φ' c : Matrix n n ℂ) a a‖ ≤ 1 := fun a => norm_entry_le (φ' c) a a
  have hκ : ∀ a, |κ a| ≤ 1 := fun a => by
    have h1 := congrFun (congrFun hD a) a
    rw [diagonal_apply_eq] at h1
    have h2 : part ζ (φ' c : Matrix n n ℂ) a a = ((1 / 2 : ℝ) : ℂ) * (ζ * (φ' c : Matrix n n ℂ) a a
        + star ζ * star ((φ' c : Matrix n n ℂ) a a)) := rfl
    have h3 := norm_add_le (ζ * (φ' c : Matrix n n ℂ) a a) (star ζ * star ((φ' c : Matrix n n ℂ) a a))
    rw [norm_mul, norm_mul, norm_star, norm_star, hζ, one_mul] at h3
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hE a]
  refine ⟨κ, fun a => (φ' c : Matrix n n ℂ) a a, hκ, hE, ?_, ?_, ?_, fun b => ?_⟩
  · have h1 : ∑ a, (φ' c : Matrix n n ℂ) a a = trace (φ' c : Matrix n n ℂ) := rfl
    rw [h1, hco, trace_conj]
  · have h1 : ∑ a, (κ a : ℂ) * (φ' c : Matrix n n ℂ) a a
        = trace ((diagonal fun a => (κ a : ℂ)) * (φ' c : Matrix n n ℂ)) := by
      simp only [trace, diag_apply, diagonal_mul]
    rw [h1, ← hD, hco, part_conj, conj_mul, trace_conj]
  · rw [← trace_diagonal, ← hD, hco, part_conj, trace_conj]
  -- the size of the rival
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Fintype.card (Lev (hgt κ L b)) := ⟨_, rfl⟩
  have hkL : L / 4 * N ≤ k := by
    rw [hk, card_lev, hN]
    have h1 := Finset.sum_le_sum fun (a : n) (_ : a ∈ Finset.univ) => le_hgt hκ L hL4 b a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    linarith
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hkL
  have hrk : 0 < r * k := mul_pos hr hk0
  have hLr : 16 ≤ L * r := by rwa [div_le_iff₀ hr] at hL
  have hbase : L * r * N ≤ 4 * (r * k) := by
    have := mul_le_mul_of_nonneg_left hkL hr.le
    linarith
  -- little is spilled
  have hspill : ∀ g ∈ F', spill (hgt κ L b) (φ' g : Matrix n n ℂ) ≤ r * k := fun g hg => by
    have h1 := spill_le hD hL0.le (show 0 < r / 16 by positivity) (hgt_sub_le hκ L b) (φ' g)
    have h2 := fsq_comm_le φ' (s := (r / 32) ^ 2 * N) (hc g) (by rw [herr]; exact hφ c hcF g hg) (by rw [herr]; exact hφ g hg c hcF)
    have h3 := (fsq_part_comm hζ (φ' c) (φ' g)).trans h2
    have h4 : (0 : ℝ) ≤ L / (r / 16) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : (L : ℝ) / (r / 16) * (4 * ((r / 32) ^ 2 * N)) = L * r * N / 16 := by
      field_simp
      ring
    have h7 : 16 * N ≤ L * r * N := mul_le_mul_of_nonneg_right hLr hN0.le
    rw [h6] at h5
    rw [← hN] at h1
    linarith
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_weighted φ' (hgt_le hκ L b) hrk
  refine ⟨ψ, fun g hg g' hg' => ?_, ?_⟩
  · rw [← hk]
    refine hψ2 g g' (hspill g (hF hg)) (hspill g' (hF hg')) (hspill _ (hFF g hg g' hg')) ?_
    rw [herr, Nat.cast_mul, Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_left (hφ g (hF hg) g' (hF hg')) (show (0 : ℝ) ≤ 2 * L by positivity)
    have h2 : (2 * L : ℝ) * ((r / 32) ^ 2 * N) = L * r * N / 512 * r := by ring
    have h3 : (L * r * N / 512 : ℝ) * r ≤ L * r * N / 512 * 1 :=
      mul_le_mul_of_nonneg_left hr1 (by positivity)
    have h4 : (0 : ℝ) ≤ L * r * N := by positivity
    linarith
  · have h1 := hψ1 c (hspill c hcF)
    have h2 := norm_trace_sq_le ((ψ c : Matrix (Lev (hgt κ L b)) (Lev (hgt κ L b)) ℂ)
      - (amp (2 * L) (φ' c : Matrix n n ℂ)).submatrix (lev (hgt_le hκ L b)) (lev (hgt_le hκ L b)))
    rw [trace_sub, trace_lev, ← hk] at h2
    rw [← hk]
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 hk0.le).trans_eq ?_)
    ring

/-! ### Other names for the basis vectors -/

/-- An approximate representation on any finite set, as a model. -/
theorem exists_fin_model {q : Type} [Fintype q] [DecidableEq q] (ψ : G → unitaryGroup q ℂ) :
    ∃ φ : G → UMat (Fintype.card q),
      (∀ g h, fsq ((φ (g * h) : Mat (Fintype.card q)) - (φ g : Mat (Fintype.card q)) * (φ h : Mat (Fintype.card q)))
        = fsq (err ψ g h)) ∧
      (∀ g h, fsq ((φ g : Mat (Fintype.card q)) - (φ h : Mat (Fintype.card q)))
        = fsq ((ψ g : Matrix q q ℂ) - (ψ h : Matrix q q ℂ))) ∧
      ∀ g, trace (φ g : Mat (Fintype.card q)) = trace (ψ g : Matrix q q ℂ) := by
  obtain ⟨e, -⟩ : ∃ e : Fin (Fintype.card q) ≃ q, True := ⟨(Fintype.equivFin q).symm, trivial⟩
  have hmul : ∀ A B : Matrix q q ℂ, (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := fun A B =>
    (submatrix_mul_equiv A B e e e).symm
  have hfsq : ∀ A : Matrix q q ℂ, fsq (A.submatrix e e) = fsq A := fun A => by
    show ∑ i, ∑ j, ‖A (e i) (e j)‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2
    rw [← Equiv.sum_comp e fun i => ∑ j, ‖A i j‖ ^ 2]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e fun j => ‖A (e i) j‖ ^ 2
  have hunit : ∀ g, (ψ g : Matrix q q ℂ).submatrix e e ∈ unitaryGroup (Fin (Fintype.card q)) ℂ := fun g => by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, ← hmul, unit_right,
      submatrix_one e e.injective]
  refine ⟨fun g => ⟨(ψ g : Matrix q q ℂ).submatrix e e, hunit g⟩, fun g h => ?_, fun g h => ?_, fun g => ?_⟩
  · show fsq ((ψ (g * h) : Matrix q q ℂ).submatrix e e
      - (ψ g : Matrix q q ℂ).submatrix e e * (ψ h : Matrix q q ℂ).submatrix e e) = _
    rw [← hmul, ← hfsq (err ψ g h)]
    rfl
  · show fsq ((ψ g : Matrix q q ℂ).submatrix e e - (ψ h : Matrix q q ℂ).submatrix e e) = _
    rw [← hfsq ((ψ g : Matrix q q ℂ) - (ψ h : Matrix q q ℂ))]
    rfl
  · show ∑ i, (ψ g : Matrix q q ℂ) (e i) (e i) = ∑ i, (ψ g : Matrix q q ℂ) i i
    exact Equiv.sum_comp e fun i => (ψ g : Matrix q q ℂ) i i

end

end LocallyIndicableNonsofic.Perfect
