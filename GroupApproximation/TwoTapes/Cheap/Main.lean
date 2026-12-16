import GroupApproximation.TwoTapes.Cheap.Good
import GroupApproximation.TwoTapes.Lamps.CornerOp

/-!
# Cheap copies and a doubled switch: the theorem

* `norm_submatrix`: the operator norm of a matrix does not change when the rows and the columns get new names, so the result of
  `Good.lean`, for matrices with the rows `0, …, d - 1`, holds for all finite sets of rows;
* `close`: finitely many products, up to a small error, force the matrix of `c` to be close to `1`;
* `statement`: the theorem, in the words of `Statement.lean`.

There are no assumptions besides those in `Statement.lean`.
-/

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Cheap

open Hotel

noncomputable section

/-! ### New names for the rows and the columns -/

section Names

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem norm_submatrix_le (e : m ≃ n) (A : Matrix n n ℂ) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  refine Lamps.norm_le_of_fsq (norm_nonneg _) fun Y => ?_
  have h1 : ∀ i j, (A.submatrix e e * Y) i j = (A * Y.submatrix e.symm id) (e i) j := fun i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv e _ _ fun k => ?_
    show A (e i) (e k) * Y k j = A (e i) (e k) * Y (e.symm (e k)) j
    rw [e.symm_apply_apply]
  have h2 : fsq (A.submatrix e e * Y) = fsq (A * Y.submatrix e.symm id) := by
    show ∑ i, ∑ j, ‖(A.submatrix e e * Y) i j‖ ^ 2 = ∑ i, ∑ j, ‖(A * Y.submatrix e.symm id) i j‖ ^ 2
    exact Fintype.sum_equiv e _ _ fun i => Finset.sum_congr rfl fun j _ => by rw [h1]
  have h3 : fsq (Y.submatrix e.symm id) = fsq Y := by
    show ∑ i, ∑ j, ‖Y (e.symm i) j‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  have h4 := Lamps.fsq_mul_le_norm A (Y.submatrix e.symm id)
  rw [h3] at h4
  rw [h2]
  exact h4

theorem norm_submatrix (e : m ≃ n) (A : Matrix n n ℂ) : ‖A.submatrix e e‖ = ‖A‖ := by
  have h := norm_submatrix_le e.symm (A.submatrix e e)
  have h1 : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j
    show A (e (e.symm i)) (e (e.symm j)) = A i j
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rw [h1] at h
  exact le_antisymm (norm_submatrix_le e A) h

/-- A unitary matrix with new names. -/
def ren (e : m ≃ n) (u : unitaryGroup n ℂ) : unitaryGroup m ℂ :=
  ⟨(u : Matrix n n ℂ).submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp u.2,
      Matrix.submatrix_one_equiv]⟩

end Names

/-! ### The theorem -/

/-- **Finitely many products force the matrix of `c` to be close to `1`.** -/
theorem close {S G : Type} [Fintype S] [Group G] (D : Doubled S G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset G) (ε : ℝ), 0 < ε ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, ‖(φ (a * b) : Matrix n n ℂ) - (φ a : Matrix n n ℂ) * (φ b : Matrix n n ℂ)‖ ≤ ε) →
        ‖(φ D.c : Matrix n n ℂ) - 1‖ ≤ δ := by
  obtain ⟨F, ε, hε, h⟩ := eventually_lateOp.1 (late_close D hδ)
  refine ⟨F, ε, hε, ?_⟩
  intro n _ _ φ hφ
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card n) ≃ n) := ⟨(Fintype.equivFin n).symm⟩
  have h1 : ‖((ren e (φ D.c) : UMat (Fintype.card n)) : Mat (Fintype.card n)) - 1‖ ≤ δ :=
    h ⟨Fintype.card n, fun g => ren e (φ g)⟩ fun a ha b hb => by
      have e1 : (φ (a * b) : Matrix n n ℂ).submatrix e e
          - (φ a : Matrix n n ℂ).submatrix e e * (φ b : Matrix n n ℂ).submatrix e e
          = ((φ (a * b) : Matrix n n ℂ) - (φ a : Matrix n n ℂ) * (φ b : Matrix n n ℂ)).submatrix e e := by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_sub]; rfl
      have h2 := hφ a ha b hb
      rw [← norm_submatrix e, ← e1] at h2
      exact h2
  have e2 : ((φ D.c : Matrix n n ℂ) - 1).submatrix e e
      = (φ D.c : Matrix n n ℂ).submatrix e e - (1 : Matrix n n ℂ).submatrix e e := by
    rw [Matrix.submatrix_sub]; rfl
  rw [Matrix.submatrix_one_equiv] at e2
  rw [← norm_submatrix e, e2]
  exact h1

/-- **The theorem.** -/
theorem statement : Statement := by
  refine ⟨?_, ?_⟩
  · -- the matrices of `c` tend to `1`
    intro G _ H d φ hφ
    obtain ⟨S, hS, D, hD⟩ := H.exists_doubled
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨F, ε, hε, h⟩ := close D (half_pos hδ)
    have h1 : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ b ∈ F, ‖(φ n (a * b) : Matrix (Fin (d n)) (Fin (d n)) ℂ)
        - (φ n a : Matrix (Fin (d n)) (Fin (d n)) ℂ) * (φ n b : Matrix (Fin (d n)) (Fin (d n)) ℂ)‖ ≤ ε :=
      (eventually_all_finset F).2 fun a _ => (eventually_all_finset F).2 fun b _ => (hφ a b).eventually_le_const hε
    filter_upwards [h1] with n hn
    have h2 := h (φ n) hn
    rw [hD] at h2
    rw [dist_zero_right, norm_norm]
    exact h2.trans_lt (half_lt_self hδ)
  · -- the group is not MF
    intro G _ _ H hc
    obtain ⟨S, hS, D, hD⟩ := H.exists_doubled
    rintro ⟨X, _, ρ, hρ⟩
    choose lift hlift using fun g : G => QuotientGroup.mk_surjective (ρ g)
    have hmul := normMatrixCorona_lift_eventually_multiplicative X ρ lift hlift
    have hρc : ρ H.c ≠ 1 := fun h1 => hc (hρ (h1.trans (map_one ρ).symm))
    obtain ⟨δ, hδ, hsep⟩ := normMatrixCorona_lift_frequently_marked_separated X ρ lift hlift hρc
    have hδ3 : 0 < δ / 3 := by positivity
    obtain ⟨F, ε, hε, h⟩ := close D hδ3
    have h1 : ∀ᶠ k in cofinite, ∀ a ∈ F, ∀ b ∈ F, ‖(lift (a * b) k : Matrix (X k) (X k) ℂ)
        - (lift a k : Matrix (X k) (X k) ℂ) * (lift b k : Matrix (X k) (X k) ℂ)‖ ≤ ε :=
      (eventually_all_finset F).2 fun a _ => (eventually_all_finset F).2 fun b _ => hmul a b ε hε
    obtain ⟨k, hk, h2, h3⟩ := (hsep.and_eventually (h1.and (hmul 1 1 (δ / 3) hδ3))).exists
    -- the matrices of `c` and of the unit are both close to `1`
    have h4 := h (fun g => lift g k) h2
    rw [hD] at h4
    have h5 : ‖(lift 1 k : Matrix (X k) (X k) ℂ) - 1‖ ≤ δ / 3 :=
      Lamps.norm_le_of_fsq hδ3.le fun Y => (Lamps.fsq_one_sub_mul (fun g => lift g k) Y).trans_le
        ((Lamps.fsq_mul_le_norm _ Y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) (fsq_nonneg Y)))
    have e1 : (lift H.c k : Matrix (X k) (X k) ℂ) - (lift 1 k : Matrix (X k) (X k) ℂ)
        = ((lift H.c k : Matrix (X k) (X k) ℂ) - 1) - ((lift 1 k : Matrix (X k) (X k) ℂ) - 1) := by abel
    have h6 := norm_sub_le ((lift H.c k : Matrix (X k) (X k) ℂ) - 1) ((lift 1 k : Matrix (X k) (X k) ℂ) - 1)
    rw [← e1] at h6
    have h7 : ‖(lift H.c k : Matrix (X k) (X k) ℂ) - 1‖ ≤ δ / 3 := h4
    linarith

end

end GroupApproximation.TwoTapes.Cheap
