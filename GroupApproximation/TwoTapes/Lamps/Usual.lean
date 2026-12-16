import GroupApproximation.Sofic.CDEOperatorMF
import GroupApproximation.Sofic.HyperlinearReduction
import GroupApproximation.Sofic.SoficAmplification
import GroupApproximation.TwoTapes.Lamps.Text

/-!
# The usual definitions give at least those of the text

The text defines sofic, hyperlinear and MF by sequences of matrices.  The usual definitions speak of finite sets
and errors, or of an embedding in a quotient.  For a countable group they imply those of the text, as Detail B
says.  So a group that does not have a property in the sense of the text does not have it in the usual sense.

* `Hyperlinear.of_isHyperlinearWeak`: for every finite set and every error there are unitary matrices that keep a
  fixed distance from each other;
* `Sofic.of_isSoficWeak`: the same with permutations, which differ in a fixed part of all places;
* `MF.of_isOperatorMF`: the group embeds in the unitary sequences modulo those that tend to `1` in norm;
* `MF.of_isCDEOperatorMF`: the group embeds in the unitary group of a norm corona of matrices;
* `Hyperlinear.of_isHyperlinear`, `Sofic.of_isSofic`: the same for the definitions of the repository, in which the
  distances are as large as possible.
-/

namespace GroupApproximation.TwoTapes.Text

open Matrix Filter Topology Lamps
open scoped ComplexOrder Matrix.Norms.L2Operator

/-! ### Matrices indexed by a finite set -/

theorem fsq_submatrix {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] (A : Matrix m n ℂ)
    (e : m' ≃ m) (f : n' ≃ n) : fsq (A.submatrix e f) = fsq A := by
  unfold fsq
  simp only [Matrix.submatrix_apply]
  rw [← e.sum_comp fun i => ∑ j, ‖A i j‖ ^ 2]
  exact Finset.sum_congr rfl fun i _ => f.sum_comp fun j => ‖A (e i) j‖ ^ 2

section Reindex

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem norm_submatrix_le (A : Matrix n n ℂ) (e : m ≃ n) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  refine norm_le_of_fsq (norm_nonneg _) fun Y => ?_
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix n Unit ℂ, Z = Y.submatrix e.symm (Equiv.refl Unit) := ⟨_, rfl⟩
  have hY : Z.submatrix e (Equiv.refl Unit) = Y := by
    subst hZ
    exact Matrix.ext fun i j => congrArg₂ Y (e.symm_apply_apply i) rfl
  have h1 : A.submatrix e e * Y = (A * Z).submatrix e (Equiv.refl Unit) := by
    rw [← hY]
    exact Matrix.submatrix_mul_equiv A Z e e (Equiv.refl Unit)
  have h2 : fsq Z = fsq Y := by rw [hZ, fsq_submatrix]
  rw [h1, fsq_submatrix, ← h2]
  exact fsq_mul_le_norm A Z

theorem norm_submatrix (A : Matrix n n ℂ) (e : m ≃ n) : ‖A.submatrix e e‖ = ‖A‖ := by
  refine le_antisymm (norm_submatrix_le A e) ?_
  have h := norm_submatrix_le (A.submatrix e e) e.symm
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h

/-- A unitary matrix indexed by a set with `d` elements, as a `d × d` matrix. -/
noncomputable def toFin (U : unitaryGroup n ℂ) : UMat (Fintype.card n) :=
  ⟨(U : Matrix n n ℂ).submatrix (Fintype.equivFin n).symm (Fintype.equivFin n).symm, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2,
      Matrix.submatrix_one_equiv]⟩

theorem toFin_mul (U V : unitaryGroup n ℂ) :
    (toFin U : Mat (Fintype.card n)) * (toFin V : Mat (Fintype.card n)) = (toFin (U * V) : Mat (Fintype.card n)) :=
  Matrix.submatrix_mul_equiv (U : Matrix n n ℂ) (V : Matrix n n ℂ) (Fintype.equivFin n).symm
    (Fintype.equivFin n).symm (Fintype.equivFin n).symm

theorem toFin_one : (toFin (1 : unitaryGroup n ℂ) : Mat (Fintype.card n)) = 1 :=
  Matrix.submatrix_one_equiv (Fintype.equivFin n).symm

theorem toFin_sub (U V : unitaryGroup n ℂ) :
    (toFin U : Mat (Fintype.card n)) - (toFin V : Mat (Fintype.card n)) =
      ((U : Matrix n n ℂ) - (V : Matrix n n ℂ)).submatrix (Fintype.equivFin n).symm (Fintype.equivFin n).symm :=
  rfl

theorem norm_toFin_sub (U V : unitaryGroup n ℂ) :
    ‖(toFin U : Mat (Fintype.card n)) - (toFin V : Mat (Fintype.card n))‖ =
      ‖(U : Matrix n n ℂ) - (V : Matrix n n ℂ)‖ := by
  rw [toFin_sub, norm_submatrix]

theorem norm_toFin_sub_one (U : unitaryGroup n ℂ) :
    ‖(toFin U : Mat (Fintype.card n)) - 1‖ = ‖(U : Matrix n n ℂ) - 1‖ := by
  have h := norm_toFin_sub U 1
  rw [toFin_one] at h
  exact h

omit [Fintype n] in
theorem perm_entry (σ : Equiv.Perm n) (x y : n) : (σ.permMatrix ℂ) x y = if σ x = y then (1 : ℂ) else 0 := by
  simp

omit [Fintype m] [Fintype n] in
/-- With other names for the places, a permutation matrix is still one. -/
theorem submatrix_perm (σ : Equiv.Perm n) (f : m ≃ n) :
    (σ.permMatrix ℂ).submatrix f f = Equiv.Perm.permMatrix ℂ ((f.trans σ).trans f.symm) := by
  ext i j
  rw [Matrix.submatrix_apply, perm_entry, perm_entry]
  by_cases h : σ (f i) = f j
  · have h1 : ((f.trans σ).trans f.symm) i = j := (Equiv.symm_apply_eq f).2 h
    rw [if_pos h, if_pos h1]
  · have h1 : ¬ ((f.trans σ).trans f.symm) i = j := fun h2 => h ((Equiv.symm_apply_eq f).1 h2)
    rw [if_neg h, if_neg h1]

end Reindex

theorem fsq_sub_div (Y : FiniteModel) (A B : Matrix Y Y ℂ) :
    fsq (A - B) / (Fintype.card Y : ℝ) = hsDistSq Y A B := by
  rw [hsDistSq, fsq]
  refine congrArg (· / (Fintype.card Y : ℝ)) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply]

theorem mnorm_toFin_sub (Y : FiniteModel) (U V : unitaryGroup Y ℂ) :
    mnorm ((toFin U : Mat (Fintype.card Y)) - (toFin V : Mat (Fintype.card Y))) =
      √(hsDistSq Y (U : Matrix Y Y ℂ) (V : Matrix Y Y ℂ)) := by
  rw [toFin_sub, mnorm, msq_eq_fsq, fsq_submatrix, fsq_sub_div]

/-! ### From finite sets to a sequence -/

variable {G : Type} [Group G]

/-- Matrices for every finite set and every error, put in a row, are a model.  `P` is a property that all matrices
have. -/
theorem exists_seq [Countable G] {κ : ℝ} (hκ : 0 < κ) {P : ∀ d, UMat d → Prop}
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (d : ℕ) (u : G → UMat d), 0 < d ∧ (∀ g, P d (u g)) ∧
      (∀ g ∈ F, ∀ k ∈ F, mnorm ((u g : Mat d) * (u k : Mat d) - (u (g * k) : Mat d)) ≤ ε) ∧
        ∀ g ∈ F, ∀ k ∈ F, g ≠ k → κ ≤ mnorm ((u g : Mat d) - (u k : Mat d))) :
    ∃ φ : Seq G, φ.IsModel ∧ (∀ n g, P (φ.d n) (φ.map n g)) ∧
      ∀ g : G, g ≠ 1 → ¬ Tendsto (fun n => mnorm ((φ.map n g : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  choose d u hd hP hm hs using fun n : ℕ => h ((Finset.range (n + 1)).image e) (1 / ((n : ℝ) + 1)) (hpos n)
  have hF : ∀ g, ∀ᶠ n : ℕ in atTop, g ∈ (Finset.range (n + 1)).image e := fun g => by
    obtain ⟨i, rfl⟩ := he g
    filter_upwards [eventually_ge_atTop i] with n hn
    exact Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hmod : (⟨d, hd, u⟩ : Seq G).IsModel := fun g k => by
    refine tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ε :=
      le_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat hε
    filter_upwards [h1, hF g, hF k] with n h2 h3 h4
    exact (hm n g h3 k h4).trans h2
  refine ⟨⟨d, hd, u⟩, hmod, hP, fun g hg ht => ?_⟩
  have hκ3 : 0 < κ / 3 := div_pos hκ three_pos
  obtain ⟨n, h1, h2, h3, h4⟩ := ((le_of_tendsto_zero ht hκ3).and
    ((le_of_tendsto_zero (hmod 1 1) hκ3).and ((hF g).and (hF 1)))).exists
  have h5 : mnorm ((u n g : Mat (d n)) - 1) ≤ κ / 3 := h1
  have h6 : mnorm ((u n 1 : Mat (d n)) * (u n 1 : Mat (d n)) - (u n (1 * 1) : Mat (d n))) ≤ κ / 3 := h2
  have e1 : (u n 1 : Mat (d n)) * (u n 1 : Mat (d n)) - (u n 1 : Mat (d n))
      = (u n 1 : Mat (d n)) * ((u n 1 : Mat (d n)) - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [mul_one (1 : G), e1, mnorm_unitary_mul] at h6
  have h7 := hs n g h3 1 h4 hg
  have h8 := mnorm_sub_le (u n g : Mat (d n)) 1 (u n 1 : Mat (d n))
  rw [mnorm_sub_rev 1 (u n 1 : Mat (d n))] at h8
  linarith

/-- The same for matrices indexed by any finite sets, with squares of distances. -/
theorem exists_seq_of_models [Countable G] {δ : ℝ} (hδ : 0 < δ) {P : ∀ d, UMat d → Prop}
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (Y : FiniteModel) (U : G → unitaryGroup Y ℂ), 0 < Fintype.card Y ∧
      (∀ g, P (Fintype.card Y) (toFin (U g))) ∧
      (∀ g ∈ F, ∀ k ∈ F, hsDistSq Y (U (g * k) : Matrix Y Y ℂ) ((U g : Matrix Y Y ℂ) * (U k : Matrix Y Y ℂ)) ≤ ε) ∧
        ∀ g ∈ F, ∀ k ∈ F, g ≠ k → δ ≤ hsDistSq Y (U g : Matrix Y Y ℂ) (U k : Matrix Y Y ℂ)) :
    ∃ φ : Seq G, φ.IsModel ∧ (∀ n g, P (φ.d n) (φ.map n g)) ∧
      ∀ g : G, g ≠ 1 → ¬ Tendsto (fun n => mnorm ((φ.map n g : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  refine exists_seq (P := P) (Real.sqrt_pos.2 hδ) fun F ε hε => ?_
  obtain ⟨Y, U, hY, hP, hm, hs⟩ := h F (ε ^ 2) (pow_pos hε 2)
  refine ⟨Fintype.card Y, fun g => toFin (U g), hY, hP, fun g hg k hk => ?_, fun g hg k hk hgk => ?_⟩
  · have h1 : mnorm ((toFin (U (g * k)) : Mat (Fintype.card Y)) - (toFin (U g * U k) : Mat (Fintype.card Y))) ≤ ε := by
      rw [mnorm_toFin_sub]
      exact Real.sqrt_le_iff.2 ⟨hε.le, hm g hg k hk⟩
    rw [← toFin_mul, mnorm_sub_rev] at h1
    exact h1
  · have h1 : √δ ≤ mnorm ((toFin (U g) : Mat (Fintype.card Y)) - (toFin (U k) : Mat (Fintype.card Y))) := by
      rw [mnorm_toFin_sub]
      exact Real.sqrt_le_sqrt (hs g hg k hk hgk)
    exact h1

/-! ### Hyperlinear -/

/-- **Hyperlinear.**  Unitary matrices for every finite set and every error, at a fixed distance from each other,
give a model as in the text. -/
theorem Hyperlinear.of_isHyperlinearWeak [Countable G] {δ : ℝ} (hδ : 0 < δ) (h : IsHyperlinearWeak G δ) :
    Hyperlinear G := by
  obtain ⟨φ, h1, -, h2⟩ := exists_seq_of_models (P := fun _ _ => True) hδ fun F ε hε => by
    obtain ⟨M⟩ := h F ε hε
    exact ⟨M.carrier, fun g => ⟨M.map g, M.isUnitary g⟩, M.nonempty, fun _ => trivial, M.multiplicative,
      M.separated⟩
  exact ⟨φ, h1, h2⟩

theorem Hyperlinear.of_isHyperlinear [Countable G] (h : IsHyperlinear G) : Hyperlinear G :=
  Hyperlinear.of_isHyperlinearWeak one_pos (isHyperlinearWeak_of_isHyperlinear one_lt_two h)

/-! ### Sofic -/

/-- **Sofic.**  Permutations for every finite set and every error, any two of which differ in at least the part `δ`
of all places, give a model of permutation matrices as in the text. -/
theorem Sofic.of_isSoficWeak [Countable G] {δ : ℝ} (hδ : 0 < δ) (h : IsSoficWeak G δ) : Sofic G := by
  refine exists_seq_of_models (P := fun d V => ∃ π : Equiv.Perm (Fin d), (V : Mat d) = π.permMatrix ℂ)
    (mul_pos two_pos hδ) fun F ε hε => ?_
  obtain ⟨M⟩ := h F (ε / 2) (half_pos hε)
  refine ⟨M.carrier, fun g => ⟨(M.map g)⁻¹.permMatrix ℂ, permMatrix_mem_unitaryGroup M.carrier _⟩, M.nonempty,
    fun g => ⟨_, submatrix_perm (M.map g)⁻¹ (Fintype.equivFin M.carrier).symm⟩, fun g hg k hk => ?_,
    fun g hg k hk hgk => ?_⟩
  · show hsDistSq M.carrier ((M.map (g * k))⁻¹.permMatrix ℂ)
      ((M.map g)⁻¹.permMatrix ℂ * (M.map k)⁻¹.permMatrix ℂ) ≤ ε
    have e : (M.map g)⁻¹.permMatrix ℂ * (M.map k)⁻¹.permMatrix ℂ = ((M.map g * M.map k)⁻¹).permMatrix ℂ := by
      rw [_root_.mul_inv_rev, Matrix.permMatrix_mul]
    rw [e, permMatrix_hsDistSq, hammingDistance_inv]
    have h1 := M.multiplicative g hg k hk
    linarith
  · show 2 * δ ≤ hsDistSq M.carrier ((M.map g)⁻¹.permMatrix ℂ) ((M.map k)⁻¹.permMatrix ℂ)
    rw [permMatrix_hsDistSq, hammingDistance_inv]
    have h1 := M.separated g hg k hk hgk
    linarith

theorem Sofic.of_isSofic [Countable G] (h : IsSofic G) : Sofic G :=
  Sofic.of_isSoficWeak (by norm_num) (isSofic_iff_weak_quarter.1 h)

/-! ### MF -/

/-- **MF.**  If the group embeds in the sequences of unitary matrices modulo those that tend to `1` in norm, it has a
strict model as in the text. -/
theorem MF.of_isOperatorMF (h : IsOperatorMF G) : MF G := by
  obtain ⟨X, hX, ρ, hρ⟩ := h
  choose lift hlift using fun g : G => QuotientGroup.mk_surjective (ρ g)
  refine ⟨⟨fun n => Fintype.card (X n), hX, fun n g => toFin (lift g n)⟩, fun g k => ?_, fun g hg ht => ?_⟩
  · refine tendsto_zero_of_le (fun n => norm_nonneg _) fun ε hε => ?_
    have h1 := normMatrixCorona_lift_eventually_multiplicative X ρ lift hlift g k ε hε
    rw [Nat.cofinite_eq_atTop] at h1
    filter_upwards [h1] with n hn
    have h2 : ‖(toFin (lift (g * k) n) : Mat (Fintype.card (X n))) -
        (toFin (lift g n * lift k n) : Mat (Fintype.card (X n)))‖ ≤ ε := by
      rw [norm_toFin_sub]
      exact hn
    rw [← toFin_mul, norm_sub_rev] at h2
    exact h2
  · have h0 : IsNullCofiniteOpSeq X (lift g) := by
      intro ε hε
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [le_of_tendsto_zero ht (half_pos hε)] with n hn
      have h1 : ‖(toFin (lift g n) : Mat (Fintype.card (X n))) - 1‖ ≤ ε / 2 := hn
      rw [norm_toFin_sub_one] at h1
      show ‖(lift g n : Matrix (X n) (X n) ℂ) - 1‖ < ε
      linarith
    have hmem : lift g ∈ nullCofiniteOpSubgroup X := h0
    refine hg (hρ ?_)
    rw [map_one, ← hlift g]
    exact (QuotientGroup.eq_one_iff (lift g)).2 hmem

/-- **MF**, in the words of Carrión, Dadarlat and Eckhardt. -/
theorem MF.of_isCDEOperatorMF [Countable G] (h : IsCDEOperatorMF G) : MF G :=
  MF.of_isOperatorMF ((isCDEOperatorMF_iff_isOperatorMF G).1 h)

end GroupApproximation.TwoTapes.Text
