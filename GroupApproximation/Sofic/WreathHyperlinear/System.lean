import GroupApproximation.Sofic.WreathHyperlinear.Lamps

/-!
# Lamp systems

A lamp system consists of unitaries `U h` for the base group and `V a` for the
lamp group that commute with each other, and a projection `P` commuting with the
lamps.  The lamp at the site `x` lives on `p x = U x P (U x)ᴴ`.

* `lin_covariant`: `U h` moves the lamp at `x` to the site `h x`, up to the
  multiplicative defect of `U`.
* `mult_close`: the product of two wreath product elements.
* `sep_same`, `sep_diff`: how two elements are told apart, up to a scalar.
-/

namespace GroupApproximation.WreathHyp

open Matrix

/-- Commuting unitaries for base and lamps, and a projection commuting with the lamps. -/
structure LampSystem (A H : Type*) [Group A] [Group H] (I : Type) [Fintype I]
    [DecidableEq I] where
  U : H → Matrix I I ℂ
  V : A → Matrix I I ℂ
  P : Matrix I I ℂ
  U_mem : ∀ h, U h ∈ Matrix.unitaryGroup I ℂ
  V_mem : ∀ a, V a ∈ Matrix.unitaryGroup I ℂ
  V_one : V 1 = 1
  P_proj : IsProj P
  U_V : ∀ h a, U h * V a = V a * U h
  P_V : ∀ a, P * V a = V a * P

/-- Conjugating a projection by two nearby unitaries. -/
theorem conj_close {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {P Q T : Matrix I I ℂ} (hP : IsProj P) (hQ : Q ∈ Matrix.unitaryGroup I ℂ)
    (hT : T ∈ Matrix.unitaryGroup I ℂ) :
    nrm (Q * P * Qᴴ - T * P * Tᴴ) ≤ 2 * nrm (Q - T) := by
  have hsplit : Q * P * Qᴴ - T * P * Tᴴ
      = (Q - T) * P * Qᴴ + T * (P * (Q - T)ᴴ) := by
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_mul_right (conjTranspose_mem hQ), nrm_mul_left hT]
  have h1 := hP.nrm_mul_right_le (Q - T)
  have h2 := hP.nrm_mul_le (Q - T)ᴴ
  rw [nrm_conjTranspose] at h2
  linarith

namespace LampSystem

variable {A H : Type*} [Group A] [Group H] {I : Type} [Fintype I] [DecidableEq I]
  (S : LampSystem A H I)

/-- The projection carrying the lamp at the site `x`. -/
noncomputable def p (x : H) : Matrix I I ℂ := S.U x * S.P * (S.U x)ᴴ

theorem p_proj (x : H) : IsProj (S.p x) := S.P_proj.conj (S.U_mem x)

theorem U_star_V (h : H) (a : A) : (S.U h)ᴴ * S.V a = S.V a * (S.U h)ᴴ := by
  have h1 : (S.U h)ᴴ * (S.V a * S.U h) * (S.U h)ᴴ = (S.U h)ᴴ * S.V a := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_conjTranspose_of_mem (S.U_mem h),
      Matrix.mul_one]
  have h2 : (S.U h)ᴴ * (S.U h * S.V a) * (S.U h)ᴴ = S.V a * (S.U h)ᴴ := by
    rw [← Matrix.mul_assoc, conjTranspose_mul_of_mem (S.U_mem h), Matrix.one_mul]
  rw [← h1, ← S.U_V, h2]

theorem p_V (x : H) (a : A) : S.p x * S.V a = S.V a * S.p x := by
  calc S.p x * S.V a = S.U x * S.P * ((S.U x)ᴴ * S.V a) := by
        simp only [p, Matrix.mul_assoc]
    _ = S.U x * (S.P * S.V a) * (S.U x)ᴴ := by
        rw [S.U_star_V]
        simp only [Matrix.mul_assoc]
    _ = (S.U x * S.V a) * S.P * (S.U x)ᴴ := by
        rw [S.P_V]
        simp only [Matrix.mul_assoc]
    _ = S.V a * S.p x := by
        rw [S.U_V]
        simp only [p, Matrix.mul_assoc]

variable [Nonempty I]

theorem nrm_p (x : H) : nrm (S.p x) = nrm S.P := by
  rw [p, nrm_mul_right (conjTranspose_mem (S.U_mem x)), nrm_mul_left (S.U_mem x)]

theorem nrm_p_mul_p (x y : H) :
    nrm (S.p x * S.p y) = nrm (S.P * ((S.U x)ᴴ * S.U y) * S.P) := by
  have hsplit : S.p x * S.p y
      = S.U x * (S.P * ((S.U x)ᴴ * S.U y) * S.P) * (S.U y)ᴴ := by
    simp only [p, Matrix.mul_assoc]
  rw [hsplit, nrm_mul_right (conjTranspose_mem (S.U_mem y)),
    nrm_mul_left (S.U_mem x)]

theorem nrm_p_mul_sub (x : H) (a b : A) (c : ℂ) :
    nrm (S.p x * (S.V a - c • S.V b)) = nrm (S.P * (S.V a - c • S.V b)) := by
  have hD : (S.U x)ᴴ * (S.V a - c • S.V b) = (S.V a - c • S.V b) * (S.U x)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      S.U_star_V, S.U_star_V]
  have hsplit : S.p x * (S.V a - c • S.V b)
      = S.U x * (S.P * (S.V a - c • S.V b)) * (S.U x)ᴴ := by
    calc S.p x * (S.V a - c • S.V b)
        = S.U x * S.P * ((S.U x)ᴴ * (S.V a - c • S.V b)) := by
          simp only [p, Matrix.mul_assoc]
      _ = _ := by
          rw [hD]
          simp only [Matrix.mul_assoc]
  rw [hsplit, nrm_mul_right (conjTranspose_mem (S.U_mem x)),
    nrm_mul_left (S.U_mem x)]

/-- `U h` carries the projection at `x` to the one at `h x`. -/
theorem p_covariant (h x : H) :
    nrm (S.U h * S.p x - S.p (h * x) * S.U h)
      ≤ 2 * nrm (S.U h * S.U x - S.U (h * x)) := by
  have hx : (S.U h * S.U x)ᴴ * S.U h = (S.U x)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      conjTranspose_mul_of_mem (S.U_mem h), Matrix.mul_one]
  have hsplit : S.U h * S.p x - S.p (h * x) * S.U h
      = (S.U h * S.U x * S.P * (S.U h * S.U x)ᴴ
          - S.U (h * x) * S.P * (S.U (h * x))ᴴ) * S.U h := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (S.U h * S.U x * S.P), hx]
    simp only [p, Matrix.mul_assoc]
  rw [hsplit, nrm_mul_right (S.U_mem h)]
  exact conj_close S.P_proj (Submonoid.mul_mem _ (S.U_mem h) (S.U_mem x))
    (S.U_mem (h * x))

omit [Nonempty I] in
/-- Reindexing the lamps by a translation that stays inside `E`. -/
theorem sum_shift {E : Finset H} {f : H → A} {h : H}
    (hsupp : ∀ x, f x ≠ 1 → x ∈ E ∧ h * x ∈ E) :
    (∑ y ∈ E, S.p y * (S.V (f (h⁻¹ * y)) - 1))
      = ∑ x ∈ E, S.p (h * x) * (S.V (f x) - 1) := by
  classical
  have hz : ∀ y, f (h⁻¹ * y) = 1 → S.p y * (S.V (f (h⁻¹ * y)) - 1) = 0 := by
    intro y hy
    rw [hy, S.V_one, sub_self, Matrix.mul_zero]
  have h1 : (∑ y ∈ (E.filter fun x ↦ f x ≠ 1).image (fun x ↦ h * x),
      S.p y * (S.V (f (h⁻¹ * y)) - 1))
      = ∑ y ∈ E, S.p y * (S.V (f (h⁻¹ * y)) - 1) := by
    apply Finset.sum_subset
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hsupp x (Finset.mem_filter.mp hx).2).2
    · intro y _ hy
      apply hz
      by_contra hne
      exact hy (Finset.mem_image.mpr ⟨h⁻¹ * y,
        Finset.mem_filter.mpr ⟨(hsupp _ hne).1, hne⟩, mul_inv_cancel_left h y⟩)
  have h2 : (∑ y ∈ (E.filter fun x ↦ f x ≠ 1).image (fun x ↦ h * x),
      S.p y * (S.V (f (h⁻¹ * y)) - 1))
      = ∑ x ∈ E.filter (fun x ↦ f x ≠ 1), S.p (h * x) * (S.V (f x) - 1) := by
    rw [Finset.sum_image (mul_right_injective h).injOn]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inv_mul_cancel_left]
  have h3 : (∑ x ∈ E.filter (fun x ↦ f x ≠ 1), S.p (h * x) * (S.V (f x) - 1))
      = ∑ x ∈ E, S.p (h * x) * (S.V (f x) - 1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    have hfx : f x = 1 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hx, hne⟩)
    rw [hfx, S.V_one, sub_self, Matrix.mul_zero]
  rw [← h1, h2, h3]

/-- `U h` carries a lamp configuration to its translate by `h`. -/
theorem lin_covariant {E : Finset H} {f : H → A} {h : H}
    (hsupp : ∀ x, f x ≠ 1 → x ∈ E ∧ h * x ∈ E) {η : ℝ}
    (hη : ∀ x ∈ E, nrm (S.U h * S.U x - S.U (h * x)) ≤ η) :
    nrm (S.U h * lin S.p E (fun x ↦ S.V (f x))
        - lin S.p E (fun x ↦ S.V (f (h⁻¹ * x))) * S.U h)
      ≤ (E.card : ℝ) * (4 * η) := by
  have e1 : lin S.p E (fun x ↦ S.V (f x))
      = 1 + ∑ x ∈ E, S.p x * (S.V (f x) - 1) := rfl
  have e2 : lin S.p E (fun x ↦ S.V (f (h⁻¹ * x)))
      = 1 + ∑ x ∈ E, S.p (h * x) * (S.V (f x) - 1) := by
    rw [← S.sum_shift hsupp]
    rfl
  have hsplit : S.U h * lin S.p E (fun x ↦ S.V (f x))
        - lin S.p E (fun x ↦ S.V (f (h⁻¹ * x))) * S.U h
      = ∑ x ∈ E, (S.U h * S.p x - S.p (h * x) * S.U h) * (S.V (f x) - 1) := by
    rw [e1, e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      add_sub_add_left_eq_sub, Matrix.mul_sum, Matrix.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hc : (S.V (f x) - 1) * S.U h = S.U h * (S.V (f x) - 1) :=
      sub_one_mul_comm (S.U_V h (f x))
    rw [Matrix.mul_assoc (S.p (h * x)), hc, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hsplit]
  refine nrm_sum_le_card_mul E _ fun x hx ↦ ?_
  have h1 := nrm_mul_sub_one_le (S.V_mem (f x))
    (S.U h * S.p x - S.p (h * x) * S.U h)
  have h2 := S.p_covariant h x
  have h3 := hη x hx
  linarith

/-- **Products in the wreath product.** -/
theorem mult_close {E : Finset H} {f f' : H → A} {h h' : H} {σ κ η : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (S.p x * S.p y) ≤ σ)
    (hκ : 4 * (E.card : ℝ) ^ 2 * σ ≤ κ)
    (hsupp : ∀ x, f' x ≠ 1 → x ∈ E ∧ h * x ∈ E)
    (hU : ∀ x ∈ E, nrm (S.U h * S.U x - S.U (h * x)) ≤ η)
    (hU' : nrm (S.U h * S.U h' - S.U (h * h')) ≤ η)
    (hV : ∀ x ∈ E, nrm (S.V (f x) * S.V (f' (h⁻¹ * x))
      - S.V (f x * f' (h⁻¹ * x))) ≤ η)
    {B B' B₁ B₂ : Matrix I I ℂ} (hB : B ∈ Matrix.unitaryGroup I ℂ)
    (hB₁ : B₁ ∈ Matrix.unitaryGroup I ℂ)
    (h1 : nrm (B - lin S.p E (fun x ↦ S.V (f x))) ≤ κ)
    (h2 : nrm (B' - lin S.p E (fun x ↦ S.V (f' x))) ≤ κ)
    (h3 : nrm (B₁ - lin S.p E (fun x ↦ S.V (f' (h⁻¹ * x)))) ≤ κ)
    (h4 : nrm (B₂ - lin S.p E (fun x ↦ S.V (f x * f' (h⁻¹ * x)))) ≤ κ) :
    nrm (B₂ * S.U (h * h') - B * S.U h * (B' * S.U h'))
      ≤ (6 + 2 * (E.card : ℝ)) * κ + (5 * (E.card : ℝ) + 1) * η := by
  set L' := lin S.p E (fun x ↦ S.V (f' x))
  set L'' := lin S.p E (fun x ↦ S.V (f' (h⁻¹ * x)))
  have e1 : nrm (B * S.U h * (L' * S.U h') - B * S.U h * (B' * S.U h')) ≤ κ := by
    rw [← Matrix.mul_sub, ← Matrix.sub_mul,
      nrm_mul_left (Submonoid.mul_mem _ hB (S.U_mem h)),
      nrm_mul_right (S.U_mem h'), nrm_sub_comm]
    exact h2
  have e2 : nrm (B * (L'' * (S.U h * S.U h')) - B * S.U h * (L' * S.U h'))
      ≤ (E.card : ℝ) * (4 * η) := by
    have hsplit : B * (L'' * (S.U h * S.U h')) - B * S.U h * (L' * S.U h')
        = B * ((L'' * S.U h - S.U h * L') * S.U h') := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsplit, nrm_mul_left hB, nrm_mul_right (S.U_mem h'), nrm_sub_comm]
    exact S.lin_covariant hsupp hU
  have e3 : nrm (B * (B₁ * (S.U h * S.U h')) - B * (L'' * (S.U h * S.U h'))) ≤ κ := by
    rw [← Matrix.mul_sub, ← Matrix.sub_mul, nrm_mul_left hB,
      nrm_mul_right (Submonoid.mul_mem _ (S.U_mem h) (S.U_mem h'))]
    exact h3
  have e4 : nrm (B * B₁ * S.U (h * h') - B * (B₁ * (S.U h * S.U h'))) ≤ η := by
    rw [← Matrix.mul_assoc B B₁, ← Matrix.mul_sub,
      nrm_mul_left (Submonoid.mul_mem _ hB hB₁), nrm_sub_comm]
    exact hU'
  have e5 : nrm (B₂ * S.U (h * h') - B * B₁ * S.U (h * h'))
      ≤ (4 + 2 * (E.card : ℝ)) * κ + (E.card : ℝ) * η := by
    classical
    rw [← Matrix.sub_mul, nrm_mul_right (S.U_mem (h * h')), nrm_sub_comm]
    exact near_lin_mul_close S.p_proj (fun x ↦ S.V_mem (f x))
      (fun x ↦ S.V_mem (f' (h⁻¹ * x))) (fun x y ↦ S.p_V x (f y)) hσ0 hσ hB hκ
      h1 h3 h4 hV
  have t1 := nrm_sub_le_sub_add_sub (B₂ * S.U (h * h')) (B * B₁ * S.U (h * h'))
    (B * S.U h * (B' * S.U h'))
  have t2 := nrm_sub_le_sub_add_sub (B * B₁ * S.U (h * h'))
    (B * (B₁ * (S.U h * S.U h'))) (B * S.U h * (B' * S.U h'))
  have t3 := nrm_sub_le_sub_add_sub (B * (B₁ * (S.U h * S.U h')))
    (B * (L'' * (S.U h * S.U h'))) (B * S.U h * (B' * S.U h'))
  have t4 := nrm_sub_le_sub_add_sub (B * (L'' * (S.U h * S.U h')))
    (B * S.U h * (L' * S.U h')) (B * S.U h * (B' * S.U h'))
  have hexp : (6 + 2 * (E.card : ℝ)) * κ + (5 * (E.card : ℝ) + 1) * η
      = ((4 + 2 * (E.card : ℝ)) * κ + (E.card : ℝ) * η)
        + (η + (κ + ((E.card : ℝ) * (4 * η) + κ))) := by ring
  rw [hexp]
  linarith

/-- **Separation at a site**, for elements with the same base component. -/
theorem sep_same {E : Finset H} {f f' : H → A} {σ κ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (S.p x * S.p y) ≤ σ)
    {B B' : Matrix I I ℂ}
    (h1 : nrm (B - lin S.p E (fun x ↦ S.V (f x))) ≤ κ)
    (h2 : nrm (B' - lin S.p E (fun x ↦ S.V (f' x))) ≤ κ)
    {x : H} (hx : x ∈ E) {c : ℂ} (hc : ‖c‖ ≤ 1) (h : H) :
    nrm (S.P * (S.V (f x) - c • S.V (f' x)))
      ≤ nrm (B * S.U h - c • (B' * S.U h)) + 2 * (κ + (E.card : ℝ) * (2 * σ)) := by
  classical
  have hBB : nrm (B * S.U h - c • (B' * S.U h)) = nrm (B - c • B') := by
    rw [← Matrix.smul_mul, ← Matrix.sub_mul, nrm_mul_right (S.U_mem h)]
  have hs1 := near_lin_site S.p_proj (fun y ↦ S.V_mem (f y)) hσ0 hσ h1 hx
  have hs2 := near_lin_site S.p_proj (fun y ↦ S.V_mem (f' y)) hσ0 hσ h2 hx
  have hsplit : S.p x * (S.V (f x) - c • S.V (f' x))
      = S.p x * (B - c • B') - (S.p x * B - S.p x * S.V (f x))
        + c • (S.p x * B' - S.p x * S.V (f' x)) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, smul_sub]
    abel
  rw [hBB, ← S.nrm_p_mul_sub x, hsplit]
  have t1 := nrm_add_le (S.p x * (B - c • B') - (S.p x * B - S.p x * S.V (f x)))
    (c • (S.p x * B' - S.p x * S.V (f' x)))
  have t2 := nrm_sub_le (S.p x * (B - c • B')) (S.p x * B - S.p x * S.V (f x))
  have t3 := (S.p_proj x).nrm_mul_le (B - c • B')
  have t4 := nrm_smul_le hc (S.p x * B' - S.p x * S.V (f' x))
  linarith

omit [Nonempty I] in
/-- **Separation in the base**, for elements with different base components. -/
theorem sep_diff {E : Finset H} {f f' : H → A} {κ s : ℝ}
    {B B' : Matrix I I ℂ}
    (h1 : nrm (B - lin S.p E (fun x ↦ S.V (f x))) ≤ κ)
    (h2 : nrm (B' - lin S.p E (fun x ↦ S.V (f' x))) ≤ κ)
    (hs : ∀ x, nrm (S.p x) ≤ s) {c : ℂ} (hc : ‖c‖ ≤ 1) (h h' : H) :
    nrm (S.U h - c • S.U h')
      ≤ nrm (B * S.U h - c • (B' * S.U h')) + 2 * (κ + (E.card : ℝ) * (2 * s)) := by
  have hs1 := near_lin_one (fun y ↦ S.V_mem (f y)) h1 hs
  have hs2 := near_lin_one (fun y ↦ S.V_mem (f' y)) h2 hs
  have hsplit : S.U h - c • S.U h'
      = (B * S.U h - c • (B' * S.U h')) - (B - 1) * S.U h
        + c • ((B' - 1) * S.U h') := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul, smul_sub]
    abel
  rw [hsplit]
  have t1 := nrm_add_le ((B * S.U h - c • (B' * S.U h')) - (B - 1) * S.U h)
    (c • ((B' - 1) * S.U h'))
  have t2 := nrm_sub_le (B * S.U h - c • (B' * S.U h')) ((B - 1) * S.U h)
  have t3 := nrm_smul_le hc ((B' - 1) * S.U h')
  rw [nrm_mul_right (S.U_mem h')] at t3
  rw [nrm_mul_right (S.U_mem h)] at t2
  linarith

end LampSystem

end GroupApproximation.WreathHyp
