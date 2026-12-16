import GroupApproximation.Sofic.WreathHyperlinear.HilbertSchmidt

/-!
# Lamps on almost disjoint projections

Let `p x` be projections whose pairwise products are small, and let `w x` be
unitaries commuting with all of them.  A lamp configuration acts almost like

  `lin p E w = 1 + ∑_{x ∈ E} p x (w x - 1)`,

which is linear, so the order of the lamps plays no role.

* `exists_unitary_near_lin`: a genuine unitary lies within `4 m² σ` of `lin p E w`,
  where `m` is the number of lamps and `σ` bounds the overlaps.
* `lin_mul_close`: `lin` is multiplicative up to `4 m² σ`.
* `near_lin_mul_close`: the same for the unitaries, with a defect in the lamp group.
* `near_lin_site`: on the projection `p x`, the unitary acts like `w x`.
-/

namespace GroupApproximation.WreathHyp

open Matrix

section Defs

variable {I : Type} [Fintype I] [DecidableEq I] {X : Type*}

/-- The linearized lamp configuration. -/
noncomputable def lin (p : X → Matrix I I ℂ) (E : Finset X) (w : X → Matrix I I ℂ) :
    Matrix I I ℂ :=
  1 + ∑ x ∈ E, p x * (w x - 1)

/-- Commuting with `w` gives commuting with `w - 1`. -/
theorem sub_one_mul_comm {P w : Matrix I I ℂ} (h : P * w = w * P) :
    (w - 1) * P = P * (w - 1) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]

/-- A projection absorbs a second copy of itself across a commuting unitary. -/
theorem IsProj.absorb {P w : Matrix I I ℂ} (hP : IsProj P) (h : P * w = w * P)
    (C : Matrix I I ℂ) : P * (w - 1) * (P * C) = P * ((w - 1) * C) := by
  calc P * (w - 1) * (P * C) = P * ((w - 1) * P) * C := by
        simp only [Matrix.mul_assoc]
    _ = (P * P) * ((w - 1) * C) := by
        rw [sub_one_mul_comm h]
        simp only [Matrix.mul_assoc]
    _ = P * ((w - 1) * C) := by rw [hP.idem]

/-- Two lamps at the same site multiply. -/
theorem IsProj.lamp_mul {P w w' : Matrix I I ℂ} (hP : IsProj P) (h : P * w = w * P) :
    P * (w * w' - 1) = P * (w - 1) + P * (w' - 1) + P * (w - 1) * (P * (w' - 1)) := by
  rw [hP.absorb h]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- One lamp, `(1 - P) + P w`, is unitary. -/
theorem IsProj.lamp_mem {P w : Matrix I I ℂ} (hP : IsProj P) (h : P * w = w * P)
    (hw : w ∈ Matrix.unitaryGroup I ℂ) :
    1 + P * (w - 1) ∈ Matrix.unitaryGroup I ℂ := by
  apply mem_of_mul_conjTranspose
  have hs : wᴴ * P = P * wᴴ := by
    have h1 := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.herm] at h1
    exact h1
  have hadj : (1 + P * (w - 1))ᴴ = 1 + P * (wᴴ - 1) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.herm, Matrix.sub_mul,
      Matrix.mul_sub, hs, Matrix.one_mul, Matrix.mul_one]
  have hprod : P * (w * wᴴ - 1) = 0 := by
    rw [mul_conjTranspose_of_mem hw, sub_self, Matrix.mul_zero]
  rw [hP.lamp_mul h] at hprod
  calc (1 + P * (w - 1)) * (1 + P * (w - 1))ᴴ
      = 1 + (P * (w - 1) + P * (wᴴ - 1) + P * (w - 1) * (P * (wᴴ - 1))) := by
        rw [hadj]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
    _ = 1 := by rw [hprod, add_zero]

end Defs

section Estimates

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {X : Type*}
  {p : X → Matrix I I ℂ}

/-- Lamps at two sites overlap at most four times as much as the projections. -/
theorem cross_le {x y : X} {w w' : Matrix I I ℂ} (hw : w ∈ Matrix.unitaryGroup I ℂ)
    (hw' : w' ∈ Matrix.unitaryGroup I ℂ) (h : p x * w = w * p x) {σ : ℝ}
    (hσ : nrm (p x * p y) ≤ σ) :
    nrm (p x * (w - 1) * (p y * (w' - 1))) ≤ 4 * σ := by
  have hsplit : p x * (w - 1) * (p y * (w' - 1))
      = (w - 1) * ((p x * p y) * (w' - 1)) := by
    rw [← sub_one_mul_comm h]
    simp only [Matrix.mul_assoc]
  rw [hsplit]
  have h1 := nrm_sub_one_mul_le hw ((p x * p y) * (w' - 1))
  have h2 := nrm_mul_sub_one_le hw' (p x * p y)
  linarith

/-- Multiplying by `lin` on the right increases the norm at most by `1 + 2m`. -/
theorem nrm_mul_lin_le {E : Finset X} {w : X → Matrix I I ℂ}
    (hp : ∀ x, IsProj (p x)) (hw : ∀ x, w x ∈ Matrix.unitaryGroup I ℂ)
    (A : Matrix I I ℂ) :
    nrm (A * lin p E w) ≤ (1 + 2 * (E.card : ℝ)) * nrm A := by
  have hterm : ∀ x ∈ E, nrm (A * (p x * (w x - 1))) ≤ 2 * nrm A := by
    intro x _
    rw [← Matrix.mul_assoc]
    have h1 := nrm_mul_sub_one_le (hw x) (A * p x)
    have h2 := (hp x).nrm_mul_right_le A
    linarith
  have hsum := nrm_sum_le_card_mul E (fun x ↦ A * (p x * (w x - 1))) hterm
  rw [lin, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum]
  have h := nrm_add_le A (∑ x ∈ E, A * (p x * (w x - 1)))
  linarith

/-- Changing the lamps by at most `η` changes `lin` by at most `m η`. -/
theorem nrm_lin_sub_lin_le {E : Finset X} {w w' : X → Matrix I I ℂ}
    (hp : ∀ x, IsProj (p x)) {η : ℝ} (hη : ∀ x ∈ E, nrm (w x - w' x) ≤ η) :
    nrm (lin p E w - lin p E w') ≤ (E.card : ℝ) * η := by
  have hsplit : lin p E w - lin p E w' = ∑ x ∈ E, p x * (w x - w' x) := by
    rw [lin, lin, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Matrix.mul_sub, sub_sub_sub_cancel_right]
  rw [hsplit]
  exact nrm_sum_le_card_mul E _ fun x hx ↦ ((hp x).nrm_mul_le _).trans (hη x hx)

variable [DecidableEq X]

/-- `lin` is multiplicative up to the overlaps. -/
theorem lin_mul_close {E : Finset X} {w w' : X → Matrix I I ℂ}
    (hp : ∀ x, IsProj (p x)) (hw : ∀ x, w x ∈ Matrix.unitaryGroup I ℂ)
    (hw' : ∀ x, w' x ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ x y, p x * w y = w y * p x) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (p x * p y) ≤ σ) :
    nrm (lin p E w * lin p E w' - lin p E (fun x ↦ w x * w' x))
      ≤ 4 * (E.card : ℝ) ^ 2 * σ := by
  set a : Matrix I I ℂ := ∑ x ∈ E, p x * (w x - 1) with ha
  set b : Matrix I I ℂ := ∑ x ∈ E, p x * (w' x - 1) with hb
  set s : Matrix I I ℂ := ∑ x ∈ E, p x * (w x - 1) * (p x * (w' x - 1)) with hs
  set o : Matrix I I ℂ := ∑ x ∈ E, ∑ y ∈ E.erase x,
    p x * (w x - 1) * (p y * (w' y - 1)) with ho
  have hab : a * b = s + o := by
    rw [ha, Matrix.sum_mul, hs, ho, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hb, Matrix.mul_sum]
    exact (Finset.add_sum_erase E
      (fun y ↦ p x * (w x - 1) * (p y * (w' y - 1))) hx).symm
  have hlin : (∑ x ∈ E, p x * (w x * w' x - 1)) = a + b + s := by
    rw [ha, hb, hs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (hp x).lamp_mul (hc x x)
  have hdiff : lin p E w * lin p E w' - lin p E (fun x ↦ w x * w' x) = o := by
    show (1 + a) * (1 + b) - (1 + ∑ x ∈ E, p x * (w x * w' x - 1)) = o
    rw [hlin]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [hab]
    abel
  rw [hdiff, ho]
  have hinner : ∀ x ∈ E, nrm (∑ y ∈ E.erase x, p x * (w x - 1) * (p y * (w' y - 1)))
      ≤ (E.card : ℝ) * (4 * σ) := by
    intro x hx
    refine (nrm_sum_le_card_mul (E.erase x) _ (b := 4 * σ) fun y hy ↦ ?_).trans ?_
    · exact cross_le (hw x) (hw' y) (hc x x)
        (hσ x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset x E)))
        (by linarith)
  refine (nrm_sum_le_card_mul E _ hinner).trans_eq ?_
  ring

/-- Near `lin p E w` there is a genuine unitary. -/
theorem exists_unitary_near_lin (E : Finset X) {w : X → Matrix I I ℂ}
    (hp : ∀ x, IsProj (p x)) (hw : ∀ x, w x ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ x y, p x * w y = w y * p x) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (p x * p y) ≤ σ) :
    ∃ B ∈ Matrix.unitaryGroup I ℂ,
      nrm (B - lin p E w) ≤ 4 * (E.card : ℝ) ^ 2 * σ := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    simp [lin]
  | insert a s has ih =>
    obtain ⟨B, hB, hBn⟩ := ih fun x hx y hy ↦
      hσ x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hb : 1 + p a * (w a - 1) ∈ Matrix.unitaryGroup I ℂ :=
      (hp a).lamp_mem (hc a a) (hw a)
    refine ⟨(1 + p a * (w a - 1)) * B, Submonoid.mul_mem _ hb hB, ?_⟩
    have hsplit : (1 + p a * (w a - 1)) * B - lin p (insert a s) w
        = (1 + p a * (w a - 1)) * (B - lin p s w)
          + ∑ y ∈ s, p a * (w a - 1) * (p y * (w y - 1)) := by
      rw [lin, lin, Finset.sum_insert has, ← Matrix.mul_sum]
      generalize p a * (w a - 1) = T
      generalize (∑ x ∈ s, p x * (w x - 1)) = S
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one]
      abel
    have hcross : nrm (∑ y ∈ s, p a * (w a - 1) * (p y * (w y - 1)))
        ≤ (s.card : ℝ) * (4 * σ) := by
      refine nrm_sum_le_card_mul s _ fun y hy ↦ ?_
      refine cross_le (hw a) (hw y) (hc a a)
        (hσ a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy) ?_)
      rintro rfl
      exact has hy
    rw [hsplit]
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_mul_left hb, Finset.card_insert_of_notMem has, Nat.cast_add, Nat.cast_one]
    have hk : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
    have hpos : 0 ≤ ((s.card : ℝ) + 1) * σ := mul_nonneg (by linarith) hσ0
    have hexp : 4 * ((s.card : ℝ) + 1) ^ 2 * σ
        = 4 * (s.card : ℝ) ^ 2 * σ + (s.card : ℝ) * (4 * σ)
          + 4 * (((s.card : ℝ) + 1) * σ) := by ring
    rw [hexp]
    linarith

/-- Unitaries near `lin` multiply like the lamps. -/
theorem near_lin_mul_close {E : Finset X} {w w' w'' : X → Matrix I I ℂ}
    (hp : ∀ x, IsProj (p x)) (hw : ∀ x, w x ∈ Matrix.unitaryGroup I ℂ)
    (hw' : ∀ x, w' x ∈ Matrix.unitaryGroup I ℂ)
    (hc : ∀ x y, p x * w y = w y * p x) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (p x * p y) ≤ σ)
    {B B' B'' : Matrix I I ℂ} (hB : B ∈ Matrix.unitaryGroup I ℂ) {κ η : ℝ}
    (hκ : 4 * (E.card : ℝ) ^ 2 * σ ≤ κ)
    (h1 : nrm (B - lin p E w) ≤ κ) (h2 : nrm (B' - lin p E w') ≤ κ)
    (h3 : nrm (B'' - lin p E w'') ≤ κ)
    (hη : ∀ x ∈ E, nrm (w x * w' x - w'' x) ≤ η) :
    nrm (B * B' - B'') ≤ (4 + 2 * (E.card : ℝ)) * κ + (E.card : ℝ) * η := by
  have e1 : nrm (B * B' - B * lin p E w') ≤ κ := by
    rw [← Matrix.mul_sub, nrm_mul_left hB]
    exact h2
  have e2 : nrm (B * lin p E w' - lin p E w * lin p E w')
      ≤ (1 + 2 * (E.card : ℝ)) * κ := by
    rw [← Matrix.sub_mul]
    refine (nrm_mul_lin_le hp hw' _).trans ?_
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have e3 := (lin_mul_close hp hw hw' hc hσ0 hσ).trans hκ
  have e4 : nrm (lin p E (fun x ↦ w x * w' x) - lin p E w'') ≤ (E.card : ℝ) * η :=
    nrm_lin_sub_lin_le hp hη
  have e5 : nrm (lin p E w'' - B'') ≤ κ := by
    rw [nrm_sub_comm]
    exact h3
  have t1 := nrm_sub_le_sub_add_sub (B * B') (B * lin p E w') B''
  have t2 := nrm_sub_le_sub_add_sub (B * lin p E w') (lin p E w * lin p E w') B''
  have t3 := nrm_sub_le_sub_add_sub (lin p E w * lin p E w')
    (lin p E (fun x ↦ w x * w' x)) B''
  have t4 := nrm_sub_le_sub_add_sub (lin p E (fun x ↦ w x * w' x)) (lin p E w'') B''
  have hexp : (4 + 2 * (E.card : ℝ)) * κ + (E.card : ℝ) * η
      = κ + ((1 + 2 * (E.card : ℝ)) * κ + (κ + ((E.card : ℝ) * η + κ))) := by ring
  rw [hexp]
  linarith

/-- On the projection at a site the configuration acts like the lamp there. -/
theorem near_lin_site {E : Finset X} {w : X → Matrix I I ℂ}
    (hp : ∀ x, IsProj (p x)) (hw : ∀ x, w x ∈ Matrix.unitaryGroup I ℂ)
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → nrm (p x * p y) ≤ σ)
    {B : Matrix I I ℂ} {κ : ℝ} (h1 : nrm (B - lin p E w) ≤ κ) {x : X} (hx : x ∈ E) :
    nrm (p x * B - p x * w x) ≤ κ + (E.card : ℝ) * (2 * σ) := by
  have hsite : p x * lin p E w - p x * w x
      = ∑ y ∈ E.erase x, p x * (p y * (w y - 1)) := by
    have hself : p x * (p x * (w x - 1)) = p x * w x - p x := by
      rw [← Matrix.mul_assoc, (hp x).idem, Matrix.mul_sub, Matrix.mul_one]
    rw [lin, ← Finset.add_sum_erase E (fun y ↦ p y * (w y - 1)) hx, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_one, hself, Matrix.mul_sum]
    abel
  have hother : nrm (∑ y ∈ E.erase x, p x * (p y * (w y - 1)))
      ≤ (E.card : ℝ) * (2 * σ) := by
    refine (nrm_sum_le_card_mul (E.erase x) _ (b := 2 * σ) fun y hy ↦ ?_).trans ?_
    · rw [← Matrix.mul_assoc]
      have h2 := nrm_mul_sub_one_le (hw y) (p x * p y)
      have h3 := hσ x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      linarith
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset x E)))
        (by linarith)
  have h2 : nrm (p x * B - p x * lin p E w) ≤ κ := by
    rw [← Matrix.mul_sub]
    exact ((hp x).nrm_mul_le _).trans h1
  have h3 := nrm_sub_le_sub_add_sub (p x * B) (p x * lin p E w) (p x * w x)
  rw [hsite] at h3
  linarith

omit [Nonempty I] [DecidableEq X] in
/-- The configuration is near the identity when the projections are thin. -/
theorem near_lin_one {E : Finset X} {w : X → Matrix I I ℂ}
    (hw : ∀ x, w x ∈ Matrix.unitaryGroup I ℂ) {B : Matrix I I ℂ} {κ s : ℝ}
    (h1 : nrm (B - lin p E w) ≤ κ) (hs : ∀ x, nrm (p x) ≤ s) :
    nrm (B - 1) ≤ κ + (E.card : ℝ) * (2 * s) := by
  have hlin : lin p E w - 1 = ∑ x ∈ E, p x * (w x - 1) := by
    rw [lin, add_sub_cancel_left]
  have h2 : nrm (lin p E w - 1) ≤ (E.card : ℝ) * (2 * s) := by
    rw [hlin]
    refine nrm_sum_le_card_mul E _ fun x _ ↦ ?_
    have h3 := nrm_mul_sub_one_le (hw x) (p x)
    have h4 := hs x
    linarith
  have h5 := nrm_sub_le_sub_add_sub B (lin p E w) 1
  linarith

end Estimates

end GroupApproximation.WreathHyp
