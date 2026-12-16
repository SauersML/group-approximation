import GroupApproximation.Sofic.Hyperlinear
import GroupApproximation.TwoTapes.Lamps.CornerOp
import GroupApproximation.TwoTapes.Lamps.NoLamps

/-!
# A countable group that is not sofic, not hyperlinear and not MF

Let `c` be a central element of `G` with square `1` that stays away from `-1` in every good enough model, such as
the central element of a lamp group.  Then in every approximate representation of `G`, for the normalised
Hilbert--Schmidt norm as well as for the operator norm, the matrices of `c` and of `1` are close.  The operator
norm is in `CornerOp.lean`.

* `no_cut`: if the errors are small on the part where `c` is near `-1`, then this part is zero;
* `center_hs`: the statement above for the Hilbert--Schmidt norm;
* `AwayFromMinusOne.awayOp`: `c` stays away from `-1` in the operator norm too;
* `AwayFromMinusOne.not_isHyperlinear`, `AwayFromMinusOne.not_isSofic`, `AwayFromMinusOne.not_isOperatorMF`;
* `exists_countable_not_hyperlinear`: the theorem for a countable group.
-/

namespace GroupApproximation.TwoTapes.Lamps

open Matrix Filter
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

theorem mnorm_le_of_fsq {k : ℕ} (hk : 0 < k) {x : Mat k} {t : ℝ} (ht : 0 ≤ t) (h : fsq x ≤ t ^ 2 * k) :
    mnorm x ≤ t := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine Real.sqrt_le_iff.2 ⟨ht, ?_⟩
  rw [msq_eq_fsq, div_le_iff₀ hk']
  exact h

variable {G : Type} [Group G] {c : G}

/-- `c` is central, has square `1`, and stays away from `-1` in every good enough model. -/
structure AwayFromMinusOne (c : G) : Prop where
  sq : c * c = 1
  comm : ∀ g, c * g = g * c
  away : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 → ε < mnorm ((M.2 c : Mat M.1) + 1)

/-- The central element of a lamp group has this property, by Theorem 3. -/
theorem LampData.away {P : Type} [Group P] (D : LampData P G) : AwayFromMinusOne D.c :=
  ⟨D.c_sq, fun g => (D.c_comm g).eq, no_minus_model D⟩

/-- **The part near `-1` is zero** as soon as finitely many errors are small on it. -/
theorem no_cut (A : AwayFromMinusOne c) : ∃ (F : Finset G) (r : ℝ), 0 < r ∧ 1 ∈ F ∧ c ∈ F ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ) {k : ℕ} {J : Matrix n (Fin k) ℂ},
      Cut φ c J → (∀ a ∈ F, ∀ b ∈ F, Small k r (err φ a b)) → k = 0 := by
  classical
  obtain ⟨ε, hε, hev⟩ := A.away
  obtain ⟨F₀, δ, hδ, h⟩ := eventually_late.1 hev
  have hF₀ : ∀ g ∈ F₀, g ∈ insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)) := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  refine ⟨insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)), min (δ ^ 2 / 340) (ε ^ 2 / 50),
    lt_min (by positivity) (by positivity), Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  intro n _ _ φ k J C hF
  by_contra hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  obtain ⟨ψ, hψ⟩ := C.exists_model A.sq A.comm
    (lt_min (by positivity) (by positivity) : 0 < min (δ ^ 2 / 340) (ε ^ 2 / 50)) hk0
  obtain ⟨h1, h2⟩ := hψ _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hF
  have r1 : min (δ ^ 2 / 340) (ε ^ 2 / 50) * k ≤ δ ^ 2 / 340 * k :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hk'.le
  have r2 : min (δ ^ 2 / 340) (ε ^ 2 / 50) * k ≤ ε ^ 2 / 50 * k :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hk'.le
  have h3 : AlmostHom F₀ δ ψ := fun g hg g' hg' => by
    refine mnorm_le_of_fsq hk0 hδ.le ?_
    have h4 := h1 g (hF₀ g hg) g' (hF₀ g' hg') (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg'))))
    rw [err] at h4
    linarith
  have h4 := h ⟨k, ψ⟩ h3 hk
  exact absurd (mnorm_le_of_fsq hk0 hε.le (by linarith)) (not_le.2 h4)

/-! ### Hilbert--Schmidt norm -/

theorem fsq_iso {n : Type} [Fintype n] [DecidableEq n] {k : ℕ} {J : Matrix n (Fin k) ℂ} (hJ : Jᴴ * J = 1) :
    fsq J = k := by
  rw [← Matrix.mul_one J, fsq_iso_mul hJ, fsq_one]

/-- In normalised Hilbert--Schmidt norm the matrices of `c` and `1` are close. -/
theorem center_hs (A : AwayFromMinusOne c) {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, fsq (err φ a b) ≤ δ * Fintype.card n) →
        fsq ((φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)) ≤ ε * Fintype.card n := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := no_cut A
  refine ⟨F, min (r * (ε / 32)) (ε / 36), lt_min (by positivity) (by positivity), ?_⟩
  intro n _ _ φ hφ
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card n := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  rw [← hN] at hφ ⊢
  obtain ⟨k, J, C⟩ := exists_cut φ c
  -- the part near `-1` is small
  have hk : (k : ℝ) ≤ ε / 32 * N := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : k = 0 := h φ C fun a ha b hb => small_of_fsq <| by
      calc fsq (err φ a b) ≤ min (r * (ε / 32)) (ε / 36) * N := hφ a ha b hb
        _ ≤ r * (ε / 32) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0
        _ = r * (ε / 32 * N) := by ring
        _ ≤ r * k := mul_le_mul_of_nonneg_left hlt.le hr.le
    rw [h1, Nat.cast_zero] at hlt
    exact absurd hlt (not_lt.2 (by positivity))
  have e1 : fsq (err φ 1 1) ≤ ε / 36 * N :=
    (hφ 1 h1F 1 h1F).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have e2 : fsq (err φ c c) ≤ ε / 36 * N :=
    (hφ _ hcF _ hcF).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have h1 := (C.near (1 : Matrix n n ℂ)).trans (fsq_sq_sub_mul φ A.sq 1)
  have h2 := fsq_one_sub_mul φ (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one] at h1
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  have h3 : fsq (J * Jᴴ) = k := by
    rw [fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso), fsq_iso C.iso]
  have h4 := fsq_add_le (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) (J * Jᴴ + J * Jᴴ)
  rw [fsq_double, h3] at h4
  have h5 : (φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)
      = -((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) + (J * Jᴴ + J * Jᴴ)) - ((φ 1 : Matrix n n ℂ) - 1) := by
    abel
  rw [h5]
  refine (fsq_sub_le _ _).trans ?_
  rw [fsq_neg]
  linarith

/-- **If `c ≠ 1`, the group is not hyperlinear.** -/
theorem AwayFromMinusOne.not_isHyperlinear (A : AwayFromMinusOne c) (hc : c ≠ 1) : ¬ IsHyperlinear G := by
  classical
  intro hG
  obtain ⟨F, δ, hδ, h⟩ := center_hs A (ε := 1 / 2) (by norm_num)
  obtain ⟨M⟩ := hG (insert 1 (insert c F)) (min δ 1) (lt_min hδ one_pos)
  have hcard : (0 : ℝ) < Fintype.card M.carrier := Nat.cast_pos.2 M.nonempty
  have hfsq : ∀ A B : Matrix M.carrier M.carrier ℂ,
      fsq (A - B) = hsDistSq M.carrier A B * Fintype.card M.carrier := fun A B => by
    rw [hsDistSq, div_mul_cancel₀ _ hcard.ne', fsq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply]
  have h1 := h (fun g => ⟨M.map g, M.isUnitary g⟩) fun a ha b hb => by
    show fsq (M.map (a * b) - M.map a * M.map b) ≤ _
    rw [hfsq]
    exact mul_le_mul_of_nonneg_right ((M.multiplicative a (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
      b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))).trans (min_le_left _ _)) hcard.le
  have h2 : fsq (M.map c - M.map 1) ≤ 1 / 2 * Fintype.card M.carrier := h1
  rw [hfsq] at h2
  have h3 := le_of_mul_le_mul_right h2 hcard
  have h4 := M.separated c (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) 1
    (Finset.mem_insert_self _ _) hc
  have h5 : min δ 1 ≤ 1 := min_le_right _ _
  linarith

/-- **If `c ≠ 1`, the group is not sofic.** -/
theorem AwayFromMinusOne.not_isSofic (A : AwayFromMinusOne c) (hc : c ≠ 1) : ¬ IsSofic G :=
  not_isSofic_of_not_isHyperlinear (A.not_isHyperlinear hc)

/-! ### Operator norm -/

section Operator

open scoped Matrix.Norms.L2Operator

theorem mnorm_le_norm {d : ℕ} (hd : d ≠ 0) (x : Mat d) : mnorm x ≤ ‖x‖ := by
  refine mnorm_le_of_fsq (Nat.pos_of_ne_zero hd) (norm_nonneg _) ?_
  have h := fsq_mul_le_norm x (1 : Mat d)
  rwa [Matrix.mul_one, fsq_one] at h

/-- The operator norm is larger, so in it `c` stays away from `-1` too. -/
theorem AwayFromMinusOne.awayOp (A : AwayFromMinusOne c) : AwayOp c := by
  refine ⟨A.sq, A.comm, ?_⟩
  obtain ⟨ε, hε, hev⟩ := A.away
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 hev
  refine ⟨F, min δ ε, lt_min hδ hε, fun d hd φ hφ hc => ?_⟩
  have h1 : ε < mnorm ((φ c : Mat d) + 1) :=
    h ⟨d, φ⟩ (fun a ha b hb => ((mnorm_le_norm hd _).trans (hφ a ha b hb)).trans (min_le_left _ _)) hd
  exact absurd ((mnorm_le_norm hd _).trans (hc.trans (min_le_right _ _))) (not_le.2 h1)

/-- **If `c ≠ 1`, the group is not MF.** -/
theorem AwayFromMinusOne.not_isOperatorMF (A : AwayFromMinusOne c) (hc : c ≠ 1) : ¬ IsOperatorMF G :=
  A.awayOp.not_isOperatorMF hc

end Operator

/-- **Theorem.**  There is a countable group that is not sofic, not hyperlinear and not MF. -/
theorem exists_countable_not_hyperlinear : ∃ (G : Type) (_ : Group G), Countable G ∧
    ¬ IsSofic G ∧ ¬ IsHyperlinear G ∧ ¬ IsOperatorMF G := by
  obtain ⟨P, G, _, _, D, hG, hc⟩ := exists_lampData
  exact ⟨G, inferInstance, hG, D.away.not_isSofic hc, D.away.not_isHyperlinear hc, D.away.not_isOperatorMF hc⟩

end

end GroupApproximation.TwoTapes.Lamps
