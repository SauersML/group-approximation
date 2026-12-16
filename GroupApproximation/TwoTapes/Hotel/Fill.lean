import GroupApproximation.TwoTapes.Complete
import GroupApproximation.TwoTapes.Maps

/-!
# Filling up

This is Lemma "fill" of the text.  A bounded symmetric list `Z` is made full by one more matrix,
`root η M = √(1 - (1 - η) M)` with `M = ∑ z* z`; the result is `fill η Z`.

* `full_fill`, `lsym_fill`: it is full and symmetric;
* `esq_fill_le`: (i), what moves `Z` by `ν` moves `fill η Z` by at most `ν / √η`;
* `lnorm_fill_sub_le`: (ii), if `Z` is within `η` of a full list `x`, then `fill η Z` is within `2 √η` of `x`;
* `cov_fill_congr`: rotating `Z` rotates `fill η Z`.
-/

open Matrix
open scoped ComplexOrder

namespace GroupApproximation.TwoTapes.Hotel

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem lnorm_full (hd : d ≠ 0) {Z : ι → Mat d} (h : Full Z) : lnorm Z = 1 := by
  have h1 : lsq Z = 1 := by
    rw [lsq_eq_gramR, h.1, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
    exact div_self (Nat.cast_ne_zero.2 hd)
  rw [lnorm, h1, Real.sqrt_one]

/-- A list with one more member, which is zero. -/
def pad (x : ι → Mat d) : ι ⊕ Unit → Mat d := Sum.elim x 0

theorem cov_pad (x : ι → Mat d) : cov (pad x) = cov x := by rw [pad, cov_sum, cov_zero, add_zero]

theorem full_of_cov {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hY : Full Y) : Full X :=
  ⟨(gramR_congr h).trans hY.1, (gramL_congr h).trans hY.2⟩

theorem lnorm_pad_sub (x y : ι → Mat d) : lnorm (pad x - pad y) = lnorm (x - y) := by
  have e : pad x - pad y = Sum.elim (x - y) 0 := by
    ext (i | i) : 1
    · rfl
    · exact sub_zero (0 : Mat d)
  have h1 : lsq (0 : Unit → Mat d) = 0 := by rw [← lnorm_sq, lnorm_zero, sq, mul_zero]
  have h2 : lsq (Sum.elim (x - y) (0 : Unit → Mat d)) = lsq (x - y) := by rw [lsq_sum, h1, add_zero]
  rw [e]
  exact congrArg Real.sqrt h2

/-! ### The square root -/

open Classical in
/-- The positive square root of `1 - (1 - η) M`. -/
def root (η : ℝ) (M : Mat d) : Mat d :=
  if h : ∃ P : Mat d, Pᴴ = P ∧ P * P = 1 - (1 - η) • M ∧ (P - ((√η : ℝ) : ℂ) • 1).PosSemidef then h.choose else 0

theorem root_spec {Z : ι → Mat d} (hB : Bdd Z) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (root η (gramR Z))ᴴ = root η (gramR Z) ∧ root η (gramR Z) * root η (gramR Z) = 1 - (1 - η) • gramR Z ∧
      (root η (gramR Z) - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
  have h := exists_root hB h0 h1
  have e : root η (gramR Z) = h.choose := by rw [root, dif_pos h]
  rw [e]
  exact h.choose_spec

/-! ### The full list -/

/-- **Filling up.** -/
def fill (η : ℝ) (Z : ι → Mat d) : ι ⊕ Unit → Mat d := Sum.elim (√(1 - η) • Z) fun _ => root η (gramR Z)

variable {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1)

include h0 h1

theorem full_fill {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) : Full (fill η Z) := by
  obtain ⟨a1, a2, a3⟩ := root_spec hB h0.le h1
  exact (completion_spec hB hs h0 h1 a1 a2 a3).1

theorem lsym_fill {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) : LSym (fill η Z) := by
  obtain ⟨a1, a2, a3⟩ := root_spec hB h0.le h1
  exact (completion_spec hB hs h0 h1 a1 a2 a3).2.1

/-- (i) -/
theorem esq_fill_le {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {S : Type*} [Fintype S] (u : S → UMat d) :
    esq u (fill η Z) ≤ η⁻¹ * esq u Z := by
  obtain ⟨a1, a2, a3⟩ := root_spec hB h0.le h1
  have h := (completion_spec hB hs h0 h1 a1 a2 a3).2.2.2
  calc esq u (fill η Z) ≤ ∑ t, η⁻¹ * lsq (lconj (u t) Z - Z) := Finset.sum_le_sum fun t _ => h (u t)
    _ = η⁻¹ * esq u Z := by rw [← Finset.mul_sum, esq]

omit h1 in
/-- (ii) -/
theorem lnorm_fill_sub_le (hη : η ≤ 1 / 4) (hd : d ≠ 0) {x Z : ι → Mat d} (hx : Full x) (hB : Bdd Z)
    (h : lnorm (Z - x) ≤ η) : lnorm (fill η Z - pad x) ≤ 2 * √η := by
  have h1 : η ≤ 1 := by linarith
  obtain ⟨a1, a2, -⟩ := root_spec hB h0.le h1
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - η) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - η := by rw [hr]; exact Real.sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
  have hr3 : 1 - η ≤ r := by nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1)]
  -- the length of `Z`
  have h3 : 1 - η ≤ lnorm Z := by
    have h4 := lnorm_le_add x Z
    rw [lnorm_full hd hx, lnorm_sub_rev] at h4
    linarith
  have h4 : 1 - 2 * η ≤ lsq Z := by
    rw [← lnorm_sq]
    have h5 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - η) h3 2
    nlinarith [sq_nonneg η]
  -- the new member is short
  have h5 : msq (root η (gramR Z)) ≤ 3 * η := by
    have e1 : ntr (1 : Mat d) = 1 := by
      rw [ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
      exact div_self (Nat.cast_ne_zero.2 hd)
    rw [msq_eq_ntr, a1, a2, map_sub, map_smul, e1, ← lsq_eq_gramR, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 1 - η), sq_nonneg η]
  -- the other members have hardly moved
  have h6 : lnorm (r • Z - x) ≤ 2 * η := by
    have e : r • Z - x = (Z - x) + (r - 1) • Z := by
      rw [sub_smul, one_smul]
      abel
    have h7 := lnorm_add_le (Z - x) ((r - 1) • Z)
    rw [← e, lnorm_rsmul, abs_of_nonpos (by linarith : r - 1 ≤ 0)] at h7
    have h8 : -(r - 1) * lnorm Z ≤ η * 1 :=
      mul_le_mul (by linarith) hB.lnorm_le (lnorm_nonneg Z) h0.le
    linarith
  -- the squares add up
  have h7 : lsq (fill η Z - pad x) = lsq (r • Z - x) + msq (root η (gramR Z)) := by
    have e : fill η Z - pad x = Sum.elim (r • Z - x) fun _ => root η (gramR Z) := by
      rw [fill, pad, hr]
      funext p
      rcases p with i | i
      · rfl
      · exact sub_zero (root η (gramR Z))
    rw [e, lsq_sum, lnorm_unit_sq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
  rw [h7, mul_pow, Real.sq_sqrt h0.le, ← lnorm_sq (r • Z - x)]
  have h8 := pow_le_pow_left₀ (lnorm_nonneg _) h6 2
  nlinarith [mul_nonneg h0.le (sub_nonneg.2 hη)]

omit h0 h1 in
/-- Rotating `Z` rotates the full list. -/
theorem cov_fill_congr {Z : ι → Mat d} {W : κ → Mat d} (h : cov Z = cov W) : cov (fill η Z) = cov (fill η W) := by
  rw [fill, fill, cov_sum, cov_sum, cov_rsmul, cov_rsmul, h, gramR_congr h]

end

end GroupApproximation.TwoTapes.Hotel
