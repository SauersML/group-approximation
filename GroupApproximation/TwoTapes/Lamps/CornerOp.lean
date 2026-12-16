import GroupApproximation.Sofic.OperatorMF
import GroupApproximation.TwoTapes.Lamps.Corner
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The cut in the operator norm, and MF groups

Let `c` be a central element of `G` with square `1`.  Suppose that no unitary matrices of any size obey a certain
finite part of the multiplication table of `G`, up to a small error in the operator norm, with the matrix of `c`
close to `-1` (`AwayOp c`).  Then the matrix of `c` tends to `1` in every operator norm model of `G`; so if
`c ≠ 1`, the group is not MF.  The proof cuts a model to the part of the space where the matrix of `c` is near
`-1`.  This part may be tiny, but the operator norm does not grow when we pass to it.

* `OpSmall r E`: `|E Y|² ≤ r |Y|²` for every column `Y`, so the operator norm of `E` is at most `√r`;
* `exists_herm_near_op`: a unitary matrix is as close to a Hermitian unitary matrix as its square is to `1`;
* `Cut.exists_model_op`: the model on the part where `c` is near `-1`;
* `AwayOp.center`, `AwayOp.not_isOperatorMF`: the two statements above.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix Filter
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

/-! ### The operator norm, by columns -/

section Columns

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sum_norm_mulVec_le (E : Matrix n n ℂ) (v : n → ℂ) :
    ∑ i, ‖(E *ᵥ v) i‖ ^ 2 ≤ ‖E‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := E.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h1 : ∑ i, ‖(E *ᵥ v) i‖ ^ 2 = ‖(EuclideanSpace.equiv n ℂ).symm (E *ᵥ v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have h2 : ∑ i, ‖v i‖ ^ 2 = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem fsq_mul_le_norm {m : Type} [Fintype m] (E : Matrix n n ℂ) (Y : Matrix n m ℂ) :
    fsq (E * Y) ≤ ‖E‖ ^ 2 * fsq Y := by
  unfold fsq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖Y i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sum_norm_mulVec_le E fun i => Y i j

/-- An estimate for all columns is an estimate for the operator norm. -/
theorem norm_le_of_fsq {A : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ Y : Matrix n Unit ℂ, fsq (A * Y) ≤ t ^ 2 * fsq Y) : ‖A‖ ≤ t := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun x => ?_
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n Unit ℂ, Y = Matrix.of fun i _ => x i := ⟨_, rfl⟩
  have h1 := h Y
  have h2 : fsq (A * Y) = ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ fun i => x i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, fsq, hY]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  have h3 : fsq Y = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, fsq, hY]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.univ_unique, Finset.sum_singleton]; rfl
  rw [h2, h3, ← mul_pow] at h1
  exact le_of_sq_le_sq h1 (mul_nonneg ht (norm_nonneg _))

/-- `|E Y|² ≤ r |Y|²` for every column `Y`. -/
def OpSmall {m l : Type} [Fintype m] [Fintype l] (r : ℝ) (E : Matrix m l ℂ) : Prop :=
  ∀ Y : Matrix l Unit ℂ, fsq (E * Y) ≤ r * fsq Y

theorem opSmall_of_norm {t : ℝ} {E : Matrix n n ℂ} (h : ‖E‖ ≤ t) : OpSmall (t ^ 2) E := fun Y =>
  (fsq_mul_le_norm E Y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (fsq_nonneg Y))

theorem OpSmall.norm_le {r t : ℝ} (ht : 0 ≤ t) (hr : r ≤ t ^ 2) {E : Matrix n n ℂ} (h : OpSmall r E) : ‖E‖ ≤ t :=
  norm_le_of_fsq ht fun Y => (h Y).trans (mul_le_mul_of_nonneg_right hr (fsq_nonneg Y))

/-- If `x* x` is close to `1` in the operator norm, then `x` is invertible. -/
theorem det_ne_zero_of_gram {x : Matrix n n ℂ} {r : ℝ} (hr : r < 1) (h : OpSmall r (xᴴ * x - 1)) : x.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hxv⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n Unit ℂ, Y = Matrix.of fun i _ => v i := ⟨_, rfl⟩
  have h1 : x * Y = 0 := by
    ext i j
    rw [hY]
    exact congrFun hxv i
  have h2 := h Y
  rw [Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_zero, Matrix.one_mul, zero_sub, fsq_neg] at h2
  have h3 : 0 < fsq Y := by
    refine lt_of_le_of_ne (fsq_nonneg Y) fun h4 => hv ?_
    ext i
    have h5 : ‖Y i ()‖ ^ 2 ≤ fsq Y := by
      have h6 : ‖Y i ()‖ ^ 2 = ∑ b : Unit, ‖Y i b‖ ^ 2 := by
        rw [Finset.univ_unique, Finset.sum_singleton]
      rw [h6]
      exact Finset.single_le_sum (f := fun a => ∑ b : Unit, ‖Y a b‖ ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← h4] at h5
    have h7 : Y i () = 0 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)
      |>.1 (le_antisymm h5 (sq_nonneg _)))
    rw [hY] at h7
    exact h7
  have h4 := mul_lt_mul_of_pos_right hr h3
  linarith

/-- A unitary matrix is as close to a Hermitian unitary matrix as its square is to `1`, in the operator norm. -/
theorem exists_herm_near_op (U : unitaryGroup n ℂ) : ∃ V : unitaryGroup n ℂ,
    (V : Matrix n n ℂ)ᴴ = (V : Matrix n n ℂ) ∧
      ‖(V : Matrix n n ℂ) - (U : Matrix n n ℂ)‖ ≤ ‖(U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1‖ := by
  obtain ⟨k, J, hJ, h⟩ := exists_reflection U
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℂ, V = 1 - J * Jᴴ - J * Jᴴ := ⟨_, rfl⟩
  have hVh : Vᴴ = V := by
    rw [hV]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have hVV : V * V = 1 := by
    rw [hV]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP]
    abel
  refine ⟨⟨V, ?_⟩, hVh, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, hVh, hVV]
  · refine norm_le_of_fsq (norm_nonneg _) fun Y => ?_
    have h1 := h Y
    rw [← hV] at h1
    exact h1.trans (fsq_mul_le_norm _ Y)

end Columns

/-! ### The cut -/

variable {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G]

namespace Cut

variable {φ : G → unitaryGroup n ℂ} {c : G} {k : ℕ} {J : Matrix n (Fin k) ℂ} {r : ℝ}

/-- The reflection is close to `φ c`. -/
theorem near_col (C : Cut φ c J) (hc : c * c = 1) (h1 : OpSmall r (err φ 1 1)) (h2 : OpSmall r (err φ c c)) :
    OpSmall (4 * r) (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) := fun Y => by
  have h3 := (C.near Y).trans (fsq_sq_sub_mul φ hc Y)
  linarith [h1 Y, h2 Y]

/-- Because `c` is central, little is moved out of the part. -/
theorem leak_col (C : Cut φ c J) (hc : c * c = 1) {g : G} (hg : c * g = g * c) (h1 : OpSmall r (err φ 1 1))
    (h2 : OpSmall r (err φ c c)) (h3 : OpSmall r (err φ c g)) (h4 : OpSmall r (err φ g c)) :
    OpSmall (10 * r) (C.leak g) := fun Y => by
  have hJ : fsq (J * Y) = fsq Y := fsq_iso_mul C.iso Y
  have hV := C.near_col hc h1 h2
  have e := C.leak_double hg
  obtain ⟨V, hVe⟩ : ∃ V : Matrix n n ℂ, V = 1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ) := ⟨_, rfl⟩
  rw [← hVe] at hV e
  have e1 : C.leak g * Y + C.leak g * Y = V * ((φ g : Matrix n n ℂ) * (J * Y))
      - (φ g : Matrix n n ℂ) * (V * (J * Y)) + (err φ g c * (J * Y) - err φ c g * (J * Y)) := by
    rw [← Matrix.add_mul, e]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
  have b1 := hV ((φ g : Matrix n n ℂ) * (J * Y))
  rw [fsq_unit_mul (φ g), hJ] at b1
  have b2 := hV (J * Y)
  rw [hJ] at b2
  have b3 := h4 (J * Y)
  rw [hJ] at b3
  have b4 := h3 (J * Y)
  rw [hJ] at b4
  have c1 := fsq_add_le (V * ((φ g : Matrix n n ℂ) * (J * Y)) - (φ g : Matrix n n ℂ) * (V * (J * Y)))
    (err φ g c * (J * Y) - err φ c g * (J * Y))
  rw [← e1, fsq_double] at c1
  have c2 := fsq_sub_le (V * ((φ g : Matrix n n ℂ) * (J * Y))) ((φ g : Matrix n n ℂ) * (V * (J * Y)))
  rw [fsq_unit_mul (φ g) (V * (J * Y))] at c2
  have c3 := fsq_sub_le (err φ g c * (J * Y)) (err φ c g * (J * Y))
  linarith

/-- The compressions are nearly unitary. -/
theorem gram_col (C : Cut φ c J) {g : G} (h : OpSmall r (C.leak g)) : OpSmall r ((C.comp g)ᴴ * C.comp g - 1) :=
  fun Y => by
    rw [C.gram_eq g, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, Matrix.mul_assoc]
    exact ((fsq_iso_star_mul_le C.iso _).trans_eq (fsq_star_mul _ _)).trans (h Y)

/-- The compressions do not increase lengths. -/
theorem comp_col_le (C : Cut φ c J) (g : G) (Y : Matrix (Fin k) Unit ℂ) : fsq (C.comp g * Y) ≤ fsq Y := by
  have h1 : C.comp g * Y = Jᴴ * ((φ g : Matrix n n ℂ) * (J * Y)) := by
    rw [comp]; simp only [Matrix.mul_assoc]
  rw [h1]
  refine (fsq_iso_star_mul_le C.iso _).trans_eq ?_
  rw [fsq_unit_mul, fsq_iso_mul C.iso]

/-- The compressions are nearly multiplicative. -/
theorem comp_mul_col (C : Cut φ c J) {g h : G} (h1 : OpSmall r (err φ g h)) (h2 : OpSmall (10 * r) (C.leak h)) :
    OpSmall (22 * r) (C.comp (g * h) - C.comp g * C.comp h) := fun Y => by
  have e : (C.comp (g * h) - C.comp g * C.comp h) * Y
      = Jᴴ * (err φ g h * (J * Y)) + Jᴴ * ((φ g : Matrix n n ℂ) * (C.leak h * Y)) := by
    rw [C.comp_mul_eq g h]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  have b1 := (fsq_iso_star_mul_le C.iso (err φ g h * (J * Y))).trans (h1 (J * Y))
  rw [fsq_iso_mul C.iso] at b1
  have b2 := fsq_iso_star_mul_le C.iso ((φ g : Matrix n n ℂ) * (C.leak h * Y))
  rw [fsq_unit_mul] at b2
  have b3 := fsq_add_le (Jᴴ * (err φ g h * (J * Y))) (Jᴴ * ((φ g : Matrix n n ℂ) * (C.leak h * Y)))
  rw [e]
  linarith [h2 Y]

/-- On the part, `c` is near `-1`. -/
theorem comp_center_col (C : Cut φ c J) (hc : c * c = 1) (h1 : OpSmall r (err φ 1 1))
    (h2 : OpSmall r (err φ c c)) : OpSmall (4 * r) (C.comp c + 1) := fun Y => by
  rw [C.comp_center_eq, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, Matrix.mul_assoc]
  have h3 := (fsq_iso_star_mul_le C.iso _).trans (C.near_col hc h1 h2 (J * Y))
  rwa [fsq_iso_mul C.iso] at h3

/-- **The cut, for the operator norm.**  One map `ψ` into the unitaries of the part serves all finite sets of
products. -/
theorem exists_model_op (C : Cut φ c J) (hc : c * c = 1) (hcen : ∀ g, c * g = g * c) (hr : 0 ≤ r) (hr1 : r ≤ 1 / 20) :
    ∃ ψ : G → unitaryGroup (Fin k) ℂ, ∀ F : Finset G, 1 ∈ F → c ∈ F →
      (∀ a ∈ F, ∀ b ∈ F, OpSmall r (err φ a b)) →
        (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → OpSmall (208 * r) (err ψ g h)) ∧
          OpSmall (28 * r) ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) := by
  have hex : ∀ g, ∃ w : unitaryGroup (Fin k) ℂ, (C.comp g).det ≠ 0 → ∀ Y : Matrix (Fin k) Unit ℂ,
      fsq (((w : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * Y) ≤ fsq (((C.comp g)ᴴ * C.comp g - 1) * Y) := by
    intro g
    by_cases h : (C.comp g).det = 0
    · exact ⟨1, fun h' => absurd h h'⟩
    · obtain ⟨w, hw⟩ := round_det_mul (C.comp g) h
      exact ⟨w, fun _ Y => hw Y⟩
  choose ψ hψ using hex
  refine ⟨ψ, fun F h1 hcF hF => ?_⟩
  have hleak : ∀ g ∈ F, OpSmall (10 * r) (C.leak g) := fun g hg =>
    C.leak_col hc (hcen g) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF g hg) (hF g hg c hcF)
  have hround : ∀ g ∈ F, OpSmall (10 * r) ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) := fun g hg Y =>
    (hψ g (det_ne_zero_of_gram (by linarith) (C.gram_col (hleak g hg))) Y).trans (C.gram_col (hleak g hg) Y)
  constructor
  · intro g hg h hh hgh Y
    have e : err ψ g h * Y = (((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)) * Y
          + (C.comp (g * h) - C.comp g * C.comp h) * Y)
        - (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * (C.comp h * Y)
          + (ψ g : Matrix (Fin k) (Fin k) ℂ) * (((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h) * Y)) := by
      rw [err]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have b1 := hround (g * h) hgh Y
    have b2 := C.comp_mul_col (hF g hg h hh) (hleak h hh) Y
    have b3 := (hround g hg (C.comp h * Y)).trans
      (mul_le_mul_of_nonneg_left (C.comp_col_le h Y) (by linarith : (0 : ℝ) ≤ 10 * r))
    have b4 := hround h hh Y
    have c1 := fsq_add_le (((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)) * Y)
      ((C.comp (g * h) - C.comp g * C.comp h) * Y)
    have c2 := fsq_add_le (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * (C.comp h * Y))
      ((ψ g : Matrix (Fin k) (Fin k) ℂ) * (((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h) * Y))
    rw [fsq_unit_mul] at c2
    rw [e]
    refine (fsq_sub_le _ _).trans ?_
    linarith
  · intro Y
    have e : ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) * Y
        = ((ψ c : Matrix (Fin k) (Fin k) ℂ) - C.comp c) * Y + (C.comp c + 1) * Y := by
      rw [← Matrix.add_mul]
      congr 1
      abel
    rw [e]
    refine (fsq_add_le _ _).trans ?_
    linarith [hround c hcF Y, C.comp_center_col hc (hF 1 h1 1 h1) (hF c hcF c hcF) Y]

end Cut

/-! ### MF groups -/

/-- `c` is central, has square `1`, and no unitary matrices obey a certain finite part of the multiplication table,
up to a certain error in the operator norm, with the matrix of `c` as close to `-1`. -/
structure AwayOp (c : G) : Prop where
  sq : c * c = 1
  comm : ∀ g, c * g = g * c
  away : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ d : ℕ, d ≠ 0 → ∀ φ : G → unitaryGroup (Fin d) ℂ,
    (∀ a ∈ F, ∀ b ∈ F, ‖(φ (a * b) : Matrix (Fin d) (Fin d) ℂ)
      - (φ a : Matrix (Fin d) (Fin d) ℂ) * (φ b : Matrix (Fin d) (Fin d) ℂ)‖ ≤ δ) →
        ¬ ‖(φ c : Matrix (Fin d) (Fin d) ℂ) + 1‖ ≤ δ

variable {c : G}

/-- **The part near `-1` is zero** as soon as finitely many errors are small. -/
theorem AwayOp.no_cut (A : AwayOp c) : ∃ (F : Finset G) (r : ℝ), 0 < r ∧ 1 ∈ F ∧ c ∈ F ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ) {k : ℕ} {J : Matrix n (Fin k) ℂ},
      Cut φ c J → (∀ a ∈ F, ∀ b ∈ F, OpSmall r (err φ a b)) → k = 0 := by
  classical
  obtain ⟨F₀, δ, hδ, h⟩ := A.away
  have hF₀ : ∀ g ∈ F₀, g ∈ insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)) := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  have hr : 0 < min (1 / 20) (δ ^ 2 / 208) := lt_min (by norm_num) (by positivity)
  refine ⟨insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)), min (1 / 20) (δ ^ 2 / 208), hr,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  intro n _ _ φ k J C hF
  by_contra hk
  obtain ⟨ψ, hψ⟩ := C.exists_model_op A.sq A.comm hr.le (min_le_left _ _)
  obtain ⟨h1, h2⟩ := hψ _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hF
  have h3 : min (1 / 20) (δ ^ 2 / 208) ≤ δ ^ 2 / 208 := min_le_right _ _
  have h4 := sq_nonneg δ
  refine h k hk ψ (fun g hg g' hg' => ?_) (h2.norm_le hδ.le (by linarith))
  exact (h1 g (hF₀ g hg) g' (hF₀ g' hg') (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg'))))).norm_le hδ.le (by linarith)

/-- In operator norm the matrices of `c` and `1` are close. -/
theorem AwayOp.center (A : AwayOp c) {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, ‖err φ a b‖ ≤ δ) → ‖(φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)‖ ≤ ε := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := A.no_cut
  refine ⟨F, min √r (ε / 3), lt_min (Real.sqrt_pos.2 hr) (by positivity), ?_⟩
  intro n _ _ φ hφ
  obtain ⟨k, J, C⟩ := exists_cut φ c
  -- there is no part near `-1`
  have hk : k = 0 := h φ C fun a ha b hb => by
    have h1 := opSmall_of_norm ((hφ a ha b hb).trans (min_le_left _ _))
    rwa [Real.sq_sqrt hr.le] at h1
  subst hk
  have hJ : J * Jᴴ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  have b1 := opSmall_of_norm ((hφ 1 h1F 1 h1F).trans (min_le_right _ _))
  have b2 := opSmall_of_norm ((hφ _ hcF _ hcF).trans (min_le_right _ _))
  have h1 : ‖(φ 1 : Matrix n n ℂ) - 1‖ ≤ ε / 3 :=
    norm_le_of_fsq (by positivity) fun Y => (fsq_one_sub_mul φ Y).trans_le (b1 Y)
  have h2 : ‖1 - (φ c : Matrix n n ℂ)‖ ≤ 2 * (ε / 3) :=
    norm_le_of_fsq (by positivity) fun Y => by
      have h3 := (C.near Y).trans (fsq_sq_sub_mul φ A.sq Y)
      rw [hJ, sub_zero, sub_zero] at h3
      have h4 : (2 * (ε / 3)) ^ 2 * fsq Y = 4 * ((ε / 3) ^ 2 * fsq Y) := by ring
      rw [h4]
      linarith [b1 Y, b2 Y]
  have h3 : (φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)
      = -(1 - (φ c : Matrix n n ℂ)) - ((φ 1 : Matrix n n ℂ) - 1) := by abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  linarith

/-- **If `c ≠ 1`, the group is not MF.** -/
theorem AwayOp.not_isOperatorMF (A : AwayOp c) (hc : c ≠ 1) : ¬ IsOperatorMF G := by
  classical
  rintro ⟨X, _, ρ, hρ⟩
  choose lift hlift using fun g : G => QuotientGroup.mk_surjective (ρ g)
  have hmul := normMatrixCorona_lift_eventually_multiplicative X ρ lift hlift
  have hρc : ρ c ≠ 1 := fun h1 => hc (hρ (h1.trans (map_one ρ).symm))
  obtain ⟨δ, hδ, hsep⟩ := normMatrixCorona_lift_frequently_marked_separated X ρ lift hlift hρc
  obtain ⟨F, δ', hδ', h⟩ := A.center (half_pos hδ)
  have hev : ∀ᶠ k in cofinite, ∀ a ∈ F, ∀ b ∈ F, ‖err (fun g => lift g k) a b‖ ≤ δ' :=
    (eventually_all_finset F).2 fun a _ => (eventually_all_finset F).2 fun b _ => hmul a b δ' hδ'
  obtain ⟨k, hk1, hk2⟩ := (hsep.and_eventually hev).exists
  have h1 := h (fun g => lift g k) hk2
  have h2 : ‖(lift c k : Matrix (X k) (X k) ℂ) - (lift 1 k : Matrix (X k) (X k) ℂ)‖ ≤ δ / 2 := h1
  linarith

end

end GroupApproximation.TwoTapes.Lamps
