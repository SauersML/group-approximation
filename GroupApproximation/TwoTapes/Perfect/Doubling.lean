import GroupApproximation.TwoTapes.Lamps.Main
import GroupApproximation.TwoTapes.Perfect.Cut
import GroupApproximation.TwoTapes.Perfect.Slice

/-!
# A doubled central element, and MF groups

Let `c` be a central element of a group `A`, and suppose that every good enough approximate representation of `A` by unitary matrices
sends `c` close to `1` in the average norm `mnorm`.  In the operator norm this may fail: the part of the space where the matrix of `c`
is not near `1` may be tiny.  Now let `A` lie in a larger group `D` with an element `t` such that `t * c * t⁻¹ = c ^ 2`.  Then every
good enough approximate representation of `D` in the operator norm sends `c` close to `1` in the operator norm (`doubling_to_one`).
So `D` is not MF, unless `c = 1` (`not_isOperatorMF_of_doubling`).

*Proof.*  Suppose that the matrix of `c` is not near `1`.  By `Slice.lean`, the matrix of `t` shows that a good part of all
eigenvalues that are not `1` is far from `1`, and there is a place to cut: we take the span `S` of the eigenvectors for the
eigenvalues with real part below some number between `3/4` and `7/8`.  As `c` is central, little leaks out of `S`, in comparison with
the dimension of `S`.  So the compressions to `S`, rounded to unitary matrices, are an approximate representation of `A` in the
average norm (`exists_corner`).  There `c` is not close to `1`, which is a contradiction.
-/

namespace GroupApproximation.TwoTapes.Perfect

open Matrix Filter Lamps
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n] {A : Type} [Group A]

/-! ### The corner -/

/-- The corner, in a basis of eigenvectors. -/
theorem corner_of_diag (φ : A → unitaryGroup n ℂ) {c : A} {lam : n → ℝ}
    (hA : (φ c : Matrix n n ℂ) + (φ c : Matrix n n ℂ)ᴴ = diagonal fun a => (lam a : ℂ)) (T : unitaryGroup n ℂ) {F F' : Finset A}
    (hF : F ⊆ F') (hcF : c ∈ F') (hFF : ∀ g ∈ F, ∀ g' ∈ F, g * g' ∈ F') {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 1000) {m : ℕ}
    (hm : 2 < m * (θ / 2)) {ε : ℝ} (hε : ε = θ / (16 * m)) (h1 : ∀ g ∈ F, ∀ g' ∈ F, ‖err φ g g'‖ ≤ ε)
    (h2 : ∀ g ∈ F', ‖(φ c : Matrix n n ℂ) * (φ g : Matrix n n ℂ) - (φ g : Matrix n n ℂ) * (φ c : Matrix n n ℂ)‖ ≤ ε)
    (h3 : ‖(T : Matrix n n ℂ) * (φ c : Matrix n n ℂ)
      - (φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) * (T : Matrix n n ℂ)‖ ≤ ε) :
    ‖(φ c : Matrix n n ℂ) - 1‖ ^ 2 ≤ 2 * ε ∨ ∃ (k : ℕ) (ψ : A → UMat k), 0 < k ∧
      (∀ g ∈ F, ∀ g' ∈ F, fsq (err ψ g g') ≤ 52 * (θ * k)) ∧ (k : ℝ) / 64 ≤ 6 * (θ * k) + 2 * fsq ((ψ c : Mat k) - 1) := by
  -- the numbers
  have hm0 : (0 : ℝ) < m := by
    by_contra h
    have h4 : (m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg m)
    rw [h4, zero_mul] at hm
    linarith
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.cast_pos.1 hm0)
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hεm : 8 * m * ε = θ / 2 := by
    rw [hε, mul_div_assoc', div_eq_div_iff (by positivity) two_ne_zero]
    ring
  have hε1 : ε ≤ θ / 16 := by
    have h4 := mul_le_mul_of_nonneg_right hm1 hε0.le
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / (4 * m) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    positivity
  have hmw : m * w = 1 / 4 := by
    rw [hw, mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  -- if nothing is far from `1`, then `c` is near `1`
  obtain ⟨E, hE, hET⟩ := exists_double_entries hA h3
  by_cases hnear : ∀ a, 7 / 4 ≤ lam a
  · exact Or.inl (norm_sq_le_of_near hA hE hET hnear)
  obtain ⟨a₀, ha₀⟩ := not_forall.1 hnear
  right
  -- the place where we cut
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℝ, ∀ j, N j = (far lam (3 / 2 + j * w)).card :=
    ⟨fun j => (far lam (3 / 2 + j * w)).card, fun _ => rfl⟩
  have hN0 : N 0 = (far lam (3 / 2)).card := by rw [hN, Nat.cast_zero, zero_mul, add_zero]
  have hNm : N m = (far lam (7 / 4)).card := by
    have e : (3 / 2 + m * w : ℝ) = 7 / 4 := by
      rw [hmw]
      norm_num
    rw [hN, e]
  have hcard := card_far_le hE hET (by linarith)
  rw [← hN0, ← hNm] at hcard
  have hpos : 0 < N 0 := by
    have h4 : 0 < N m := by
      rw [hNm]
      exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a₀, mem_far.2 (not_le.1 ha₀)⟩)
    linarith
  obtain ⟨j, hj, hstep⟩ := exists_step (half_pos hθ) hm hpos hcard
  obtain ⟨S, hS⟩ : ∃ S, S = far lam (3 / 2 + j * w) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = far lam (3 / 2 + (j + 1 : ℕ) * w) := ⟨_, rfl⟩
  rw [hN, hN, ← hS, ← hK] at hstep
  have hjw : 0 ≤ j * w := mul_nonneg (Nat.cast_nonneg j) hw0.le
  have hSpos : 0 < S.card := by
    rw [hN0] at hpos
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hpos)
    refine Finset.card_pos.2 ⟨b, ?_⟩
    rw [hS, mem_far]
    linarith [mem_far.1 hb]
  have hSK : S ⊆ K := fun a ha => by
    rw [hS, mem_far] at ha
    rw [hK, mem_far]
    push_cast
    linarith
  have hS74 : ∀ a ∈ S, lam a < 7 / 4 := fun a ha => by
    rw [hS, mem_far] at ha
    have h4 : (j : ℝ) * w ≤ m * w := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj.le) hw0.le
    linarith
  have hk0 : (0 : ℝ) < S.card := Nat.cast_pos.2 hSpos
  have hJ := cols_iso (pick_inj S)
  -- little leaks out
  have hleak : ∀ g ∈ F', fsq (leak (cols (pick S)) (φ g : Matrix n n ℂ)) ≤ θ * S.card := fun g hg => by
    obtain ⟨E', hE', he⟩ := exists_comm_entries hA (h2 g hg)
    have h4 := fsq_leak_pick_le (U := φ g) hSK hw0 hE' fun a ha b hb => by
      refine weight_le (he a b) ?_
      rw [hS, mem_far] at ha
      rw [hK, mem_far, not_lt] at hb
      push_cast at hb
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    have h5 : (2 * ε / w) ^ 2 ≤ θ / 2 := by
      have h6 : 2 * ε / w = θ / 2 := by
        rw [div_eq_iff hw0.ne', ← hεm]
        linear_combination (-8 * ε) * hmw
      rw [h6, sq]
      exact mul_le_of_le_one_right (by linarith) (by linarith)
    have h6 := mul_le_mul_of_nonneg_right h5 hk0.le
    linarith
  -- the approximate representation on `S`
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_pressed hJ (V := fun g => (φ g : Matrix n n ℂ)) (fun g => unit_left (φ g))
    (fun g => unit_right (φ g)) (mul_pos hθ hk0)
  refine ⟨S.card, ψ, hSpos, fun g hg g' hg' => hψ2 g g' (hleak g (hF hg)) (hleak g' (hF hg')) (hleak _ (hFF g hg g' hg')) ?_, ?_⟩
  · refine (fsq_mul_le_norm (err φ g g') (cols (pick S))).trans ?_
    rw [fsq_of_iso hJ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ hk0.le
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (h1 g hg g' hg') 2
    have h5 := mul_le_mul_of_nonneg_left (by linarith : ε ≤ 1) hε0.le
    rw [← sq] at h5
    linarith
  · obtain ⟨P, hP⟩ : ∃ P : Mat S.card, P = (φ c : Matrix n n ℂ).submatrix (pick S) (pick S) := ⟨_, rfl⟩
    have h4 : fsq ((ψ c : Mat S.card) - P) ≤ 3 * (θ * S.card) := by
      rw [hP, ← cols_press]
      exact hψ1 c (hleak c hcF)
    have h5 : ∀ i, (1 : ℝ) / 64 ≤ ∑ j, ‖(P - 1) i j‖ ^ 2 := fun i => by
      have h6 : (P - 1) i i = (φ c : Matrix n n ℂ) (pick S i) (pick S i) - 1 := by
        rw [Matrix.sub_apply, Matrix.one_apply_eq, hP, submatrix_apply]
      have h7 : 1 / 8 ≤ ‖(P - 1) i i‖ := by
        rw [h6]
        have h8 := Complex.abs_re_le_norm ((φ c : Matrix n n ℂ) (pick S i) (pick S i) - 1)
        rw [Complex.sub_re, Complex.one_re] at h8
        have h9 := hS74 _ (pick_mem S i)
        rw [lam_eq hA] at h9
        linarith [neg_abs_le (((φ c : Matrix n n ℂ) (pick S i) (pick S i)).re - 1)]
      have h8 : ((1 : ℝ) / 8) ^ 2 ≤ ‖(P - 1) i i‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h7 2
      have h9 : ‖(P - 1) i i‖ ^ 2 ≤ ∑ j, ‖(P - 1) i j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖(P - 1) i j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have h10 : ((1 : ℝ) / 8) ^ 2 = 1 / 64 := by norm_num
      linarith
    have h6 : (S.card : ℝ) / 64 ≤ fsq (P - 1) := by
      have h7 := Finset.card_nsmul_le_sum Finset.univ (fun i => ∑ j, ‖(P - 1) i j‖ ^ 2) (1 / 64) fun i _ => h5 i
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
      have h8 : fsq (P - 1) = ∑ i, ∑ j, ‖(P - 1) i j‖ ^ 2 := rfl
      rw [h8]
      linarith
    have h7 : P - 1 = P - (ψ c : Mat S.card) + ((ψ c : Mat S.card) - 1) := by abel
    have h8 := fsq_add_le (P - (ψ c : Mat S.card)) ((ψ c : Mat S.card) - 1)
    rw [← h7, fsq_sub_comm P (ψ c : Mat S.card)] at h8
    linarith

/-- **The corner.**  Let `φ` be an approximate representation of `A` in the operator norm, `c` a central element and `T` a unitary
matrix that nearly conjugates `φ c` to its square.  If `φ c` is not near `1`, then there is an approximate representation `ψ` of `A`
in the average norm for which `ψ c` is not near `1` in the average norm. -/
theorem exists_corner (φ : A → unitaryGroup n ℂ) {c : A} (T : unitaryGroup n ℂ) {F F' : Finset A}
    (hF : F ⊆ F') (hcF : c ∈ F') (hFF : ∀ g ∈ F, ∀ g' ∈ F, g * g' ∈ F') {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 1000) {m : ℕ}
    (hm : 2 < m * (θ / 2)) {ε : ℝ} (hε : ε = θ / (16 * m)) (h1 : ∀ g ∈ F, ∀ g' ∈ F, ‖err φ g g'‖ ≤ ε)
    (h2 : ∀ g ∈ F', ‖(φ c : Matrix n n ℂ) * (φ g : Matrix n n ℂ) - (φ g : Matrix n n ℂ) * (φ c : Matrix n n ℂ)‖ ≤ ε)
    (h3 : ‖(T : Matrix n n ℂ) * (φ c : Matrix n n ℂ)
      - (φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) * (T : Matrix n n ℂ)‖ ≤ ε) :
    ‖(φ c : Matrix n n ℂ) - 1‖ ^ 2 ≤ 2 * ε ∨ ∃ (k : ℕ) (ψ : A → UMat k), 0 < k ∧
      (∀ g ∈ F, ∀ g' ∈ F, fsq (err ψ g g') ≤ 52 * (θ * k)) ∧ (k : ℝ) / 64 ≤ 6 * (θ * k) + 2 * fsq ((ψ c : Mat k) - 1) := by
  have hH : ((φ c : Matrix n n ℂ) + (φ c : Matrix n n ℂ)ᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  obtain ⟨W, lam, hW⟩ := exists_diag hH
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A → unitaryGroup n ℂ, φ' = fun g => W⁻¹ * φ g * W := ⟨_, rfl⟩
  have hco : ∀ g, (φ' g : Matrix n n ℂ) = (W : Matrix n n ℂ)ᴴ * (φ g : Matrix n n ℂ) * (W : Matrix n n ℂ) := fun g => by
    rw [hφ']
    rfl
  obtain ⟨T', hT'⟩ : ∃ T' : unitaryGroup n ℂ, (T' : Matrix n n ℂ) = (W : Matrix n n ℂ)ᴴ * (T : Matrix n n ℂ) * (W : Matrix n n ℂ) :=
    ⟨W⁻¹ * T * W, rfl⟩
  have hA : (φ' c : Matrix n n ℂ) + (φ' c : Matrix n n ℂ)ᴴ = diagonal fun a => (lam a : ℂ) := by
    have e1 : ((W : Matrix n n ℂ)ᴴ * (φ c : Matrix n n ℂ) * (W : Matrix n n ℂ))ᴴ
        = (W : Matrix n n ℂ)ᴴ * (φ c : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hco, e1, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.mul_assoc, hW, ← Matrix.mul_assoc, unit_left, Matrix.one_mul]
  refine (corner_of_diag φ' hA T' hF hcF hFF hθ hθ1 hm hε (fun g hg g' hg' => ?_) (fun g hg => ?_) ?_).imp_left fun h => ?_
  · have e : err φ' g g' = (W : Matrix n n ℂ)ᴴ * err φ g g' * (W : Matrix n n ℂ) := by
      rw [err, err, hco, hco, hco, conj_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [e, norm_conj]
    exact h1 g hg g' hg'
  · rw [hco, hco, conj_mul, conj_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, norm_conj]
    exact h2 g hg
  · rw [hT', hco, conj_mul, conj_mul, conj_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, norm_conj]
    exact h3
  · have e : (φ' c : Matrix n n ℂ) - 1 = (W : Matrix n n ℂ)ᴴ * ((φ c : Matrix n n ℂ) - 1) * (W : Matrix n n ℂ) := by
      rw [hco, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unit_left]
    rwa [e, norm_conj] at h

/-! ### The theorem -/

variable {D : Type} [Group D]

/-- **A doubled central element goes to `1` in the operator norm**, if it goes to `1` in the average norm. -/
theorem doubling_to_one (ι : A →* D) {c : A} (hc : ∀ g, c * g = g * c)
    (h1 : ∀ ε : ℝ, 0 < ε → ∃ (F : Finset A) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ) (φ : A → UMat d),
      (∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ) → mnorm ((φ c : Mat d) - 1) ≤ ε)
    {t : D} (ht : t * ι c = ι c * ι c * t) {r : ℝ} (hr : 0 < r) :
    ∃ (F : Finset D) (δ : ℝ), 0 < δ ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : D → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, ‖err φ a b‖ ≤ δ) → ‖(φ (ι c) : Matrix n n ℂ) - 1‖ ≤ r := by
  classical
  obtain ⟨F₀, δ₀, hδ₀, h0⟩ := h1 (1 / 20) (by norm_num)
  obtain ⟨θ, hθe⟩ : ∃ θ, θ = min (1 / 1000) (min (δ₀ ^ 2 / 52) (r ^ 2)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθe]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ1 : θ ≤ 1 / 1000 := hθe.trans_le (min_le_left _ _)
  have hθ2 : θ ≤ δ₀ ^ 2 / 52 := hθe.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hθ3 : θ ≤ r ^ 2 := hθe.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m, hm'⟩ := exists_nat_gt (4 / θ)
  have hm0 : (0 : ℝ) < m := (div_pos (by norm_num) hθ).trans hm'
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.cast_pos.1 hm0)
  have hm : 2 < (m : ℝ) * (θ / 2) := by
    rw [div_lt_iff₀ hθ] at hm'
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = θ / (16 * m) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    positivity
  have hε1 : ε ≤ θ / 16 := by
    rw [hε]
    exact div_le_div_of_nonneg_left hθ.le (by norm_num) (by linarith)
  obtain ⟨F', hF'⟩ : ∃ F' : Finset A, F' = insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀) := ⟨_, rfl⟩
  have hF : F₀ ⊆ F' := fun g hg => by
    rw [hF']
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have hcF : c ∈ F' := by
    rw [hF']
    exact Finset.mem_insert_self _ _
  have hFF : ∀ g ∈ F₀, ∀ g' ∈ F₀, g * g' ∈ F' := fun g hg g' hg' => by
    rw [hF']
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg'))
  refine ⟨insert t (insert (ι c * ι c) (F'.image ι)), ε / 3, by positivity, ?_⟩
  intro n _ _ φ hφ
  have mt : t ∈ insert t (insert (ι c * ι c) (F'.image ι)) := Finset.mem_insert_self _ _
  have mc : ι c * ι c ∈ insert t (insert (ι c * ι c) (F'.image ι)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mF : ∀ g ∈ F', ι g ∈ insert t (insert (ι c * ι c) (F'.image ι)) := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ι hg))
  -- the errors
  have h2 : ∀ g ∈ F', ‖(φ (ι c) : Matrix n n ℂ) * (φ (ι g) : Matrix n n ℂ)
      - (φ (ι g) : Matrix n n ℂ) * (φ (ι c) : Matrix n n ℂ)‖ ≤ ε := fun g hg => by
    have e : (φ (ι c) : Matrix n n ℂ) * (φ (ι g) : Matrix n n ℂ) - (φ (ι g) : Matrix n n ℂ) * (φ (ι c) : Matrix n n ℂ)
        = err φ (ι g) (ι c) - err φ (ι c) (ι g) := by
      rw [err, err, ← map_mul ι, ← map_mul ι, hc g]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hφ _ (mF g hg) _ (mF c hcF), hφ _ (mF c hcF) _ (mF g hg)]
  have h3 : ‖(φ t : Matrix n n ℂ) * (φ (ι c) : Matrix n n ℂ)
      - (φ (ι c) : Matrix n n ℂ) * (φ (ι c) : Matrix n n ℂ) * (φ t : Matrix n n ℂ)‖ ≤ ε := by
    have e : (φ t : Matrix n n ℂ) * (φ (ι c) : Matrix n n ℂ)
        - (φ (ι c) : Matrix n n ℂ) * (φ (ι c) : Matrix n n ℂ) * (φ t : Matrix n n ℂ)
        = err φ (ι c * ι c) t - err φ t (ι c) + err φ (ι c) (ι c) * (φ t : Matrix n n ℂ) := by
      rw [err, err, err, ht, Matrix.sub_mul]
      abel
    have h4 : ‖err φ (ι c) (ι c) * (φ t : Matrix n n ℂ)‖ ≤ ‖err φ (ι c) (ι c)‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unit_le _))
    have h5 := norm_sub_le (err φ (ι c * ι c) t) (err φ t (ι c))
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [hφ _ mc _ mt, hφ _ mt _ (mF c hcF), hφ _ (mF c hcF) _ (mF c hcF)]
  have h4 : ∀ g ∈ F₀, ∀ g' ∈ F₀, ‖err (fun g => φ (ι g)) g g'‖ ≤ ε := fun g hg g' hg' => by
    have e : err (fun g => φ (ι g)) g g' = err φ (ι g) (ι g') :=
      congrArg (fun x => (φ x : Matrix n n ℂ) - (φ (ι g) : Matrix n n ℂ) * (φ (ι g') : Matrix n n ℂ)) (map_mul ι g g')
    rw [e]
    linarith [hφ _ (mF g (hF hg)) _ (mF g' (hF hg'))]
  rcases exists_corner (fun g => φ (ι g)) (φ t) hF hcF hFF hθ hθ1 hm hε h4 h2 h3 with h | ⟨k, ψ, hk, h5, h6⟩
  · exact le_of_sq_le_sq (h.trans (by linarith)) hr.le
  · exfalso
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h7 := h0 k ψ fun g hg g' hg' => mnorm_le_of_fsq hk hδ₀.le ((h5 g hg g' hg').trans (by
      have h8 := mul_le_mul_of_nonneg_right hθ2 hk0.le
      linarith))
    have h8 := fsq_le_of_mnorm hk.ne' h7
    have h9 := mul_le_mul_of_nonneg_right hθ1 hk0.le
    linarith

/-- If an element `z ≠ 1` goes to `1` in the operator norm, in all good enough approximate representations, then the group is not
MF. -/
theorem not_isOperatorMF_of_to_one {z : D} (hz : z ≠ 1) (h : ∀ r : ℝ, 0 < r → ∃ (F : Finset D) (δ : ℝ), 0 < δ ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : D → unitaryGroup n ℂ),
        (∀ a ∈ F, ∀ b ∈ F, ‖err φ a b‖ ≤ δ) → ‖(φ z : Matrix n n ℂ) - 1‖ ≤ r) : ¬ IsOperatorMF D := by
  classical
  rintro ⟨X, _, ρ, hρ⟩
  choose lift hlift using fun g : D => QuotientGroup.mk_surjective (ρ g)
  have hmul := normMatrixCorona_lift_eventually_multiplicative X ρ lift hlift
  have hρz : ρ z ≠ 1 := fun h1 => hz (hρ (h1.trans (map_one ρ).symm))
  obtain ⟨δ, hδ, hsep⟩ := normMatrixCorona_lift_frequently_marked_separated X ρ lift hlift hρz
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨F, δ', hδ', h1⟩ := h (δ / 3) hδ3
  have hev : ∀ᶠ k in cofinite, ∀ a ∈ insert 1 F, ∀ b ∈ insert 1 F, ‖err (fun g => lift g k) a b‖ ≤ min δ' (δ / 3) :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => hmul a b _ (lt_min hδ' hδ3)
  obtain ⟨k, hk1, hk2⟩ := (hsep.and_eventually hev).exists
  have h2 := h1 (fun g => lift g k) fun a ha b hb =>
    (hk2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)).trans (min_le_left _ _)
  have h3 : ‖(lift 1 k : Matrix (X k) (X k) ℂ) - 1‖ ≤ δ / 3 := norm_le_of_fsq hδ3.le fun Y =>
    (fsq_one_sub_mul (fun g => lift g k) Y).trans_le
      (opSmall_of_norm ((hk2 1 (Finset.mem_insert_self _ _) 1 (Finset.mem_insert_self _ _)).trans (min_le_right _ _)) Y)
  have hk3 : δ ≤ ‖(lift z k : Matrix (X k) (X k) ℂ) - (lift 1 k : Matrix (X k) (X k) ℂ)‖ := hk1
  have h4 : (lift z k : Matrix (X k) (X k) ℂ) - (lift 1 k : Matrix (X k) (X k) ℂ)
      = (lift z k : Matrix (X k) (X k) ℂ) - 1 - ((lift 1 k : Matrix (X k) (X k) ℂ) - 1) := by abel
  rw [h4] at hk3
  have h5 := norm_sub_le ((lift z k : Matrix (X k) (X k) ℂ) - 1) ((lift 1 k : Matrix (X k) (X k) ℂ) - 1)
  have h6 : ‖(lift z k : Matrix (X k) (X k) ℂ) - 1‖ ≤ δ / 3 := h2
  linarith

/-- **A group with a doubled central element is not MF**, if this element goes to `1` in the average norm and is not `1`. -/
theorem not_isOperatorMF_of_doubling (ι : A →* D) {c : A} (hc : ∀ g, c * g = g * c)
    (h1 : ∀ ε : ℝ, 0 < ε → ∃ (F : Finset A) (δ : ℝ), 0 < δ ∧ ∀ (d : ℕ) (φ : A → UMat d),
      (∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ) → mnorm ((φ c : Mat d) - 1) ≤ ε)
    {t : D} (ht : t * ι c = ι c * ι c * t) (hne : ι c ≠ 1) : ¬ IsOperatorMF D :=
  not_isOperatorMF_of_to_one hne fun _ hr => doubling_to_one ι hc h1 ht hr

end

end GroupApproximation.TwoTapes.Perfect
