import GroupApproximation.TwoTapes.Energy
import Mathlib.Data.Fintype.BigOperators

/-!
# Leaving one room out of a mixture changes little

`lavg X` gives every room the same amplitude. `wcat (dropAmp i) X` has the same index set but
amplitude zero in room `i`. The two are at distance at most `√(2/m)`, products of up to three
factors at most three times that, and the second has the covariance of the mixture over the
rooms different from `i`.
-/

open scoped ComplexOrder Matrix
open Matrix

namespace GroupApproximation.TwoTapes

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- the lists `X k` with amplitudes `c k` -/
def wcat (c : κ → ℝ) (X : κ → ι → Mat d) : κ × ι → Mat d := lcat fun k => c k • X k

theorem cov_wcat (c : κ → ℝ) (X : κ → ι → Mat d) :
    cov (wcat c X) = ∑ k, (c k ^ 2) • cov (X k) := by
  rw [wcat, cov_lcat]
  exact Finset.sum_congr rfl fun k _ => cov_rsmul _ _

/-- amplitude zero in room `i`, equal amplitudes elsewhere -/
def dropAmp [DecidableEq κ] (i : κ) : κ → ℝ := fun j =>
  if j = i then 0 else (√(Fintype.card {j : κ // j ≠ i} : ℝ))⁻¹

theorem dropAmp_self [DecidableEq κ] (i : κ) : dropAmp i i = 0 := if_pos rfl

theorem dropAmp_ne [DecidableEq κ] (i : κ) (j : {j : κ // j ≠ i}) :
    dropAmp i j.1 = (√(Fintype.card {j : κ // j ≠ i} : ℝ))⁻¹ := if_neg j.2

theorem cov_drop [DecidableEq κ] (X : κ → ι → Mat d) (i : κ) :
    cov (wcat (dropAmp i) X) = cov (lavg fun j : {j : κ // j ≠ i} => X j.1) := by
  rw [cov_wcat, lavg, cov_rsmul, cov_lcat, Finset.smul_sum,
    Fintype.sum_eq_add_sum_subtype_ne _ i, dropAmp_self]
  simp only [dropAmp_ne]
  simp

theorem card_ne_add_one [DecidableEq κ] (i : κ) :
    (Fintype.card κ : ℝ) = 1 + Fintype.card {j : κ // j ≠ i} := by
  have h1 := Fintype.sum_eq_add_sum_subtype_ne (fun _ : κ => (1 : ℝ)) i
  simpa using h1

theorem full_drop [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Full (X k)) (i : κ)
    (hκ : 1 < Fintype.card κ) : Full (wcat (dropAmp i) X) := by
  have hne : Nonempty {j : κ // j ≠ i} := by
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hκ i
    exact ⟨⟨j, hj⟩⟩
  have h1 : Full (lavg fun j : {j : κ // j ≠ i} => X j.1) := Full.lavg fun j => hX j.1
  exact ⟨(gramR_congr (cov_drop X i)).trans h1.1, (gramL_congr (cov_drop X i)).trans h1.2⟩

theorem amp_bound {q c b : ℝ} (hq : 0 < q) (hc : c = (√(1 + q))⁻¹) (hb : b = (√q)⁻¹) :
    c ^ 2 + q * (c - b) ^ 2 ≤ 2 / (1 + q) := by
  have h1 : c ^ 2 = 1 / (1 + q) := by
    rw [hc, inv_pow, Real.sq_sqrt (by linarith), one_div]
  have h2 : q * b ^ 2 = 1 := by
    rw [hb, inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel₀ hq.ne']
  have h3 : (1 + q) * c ^ 2 = 1 := by
    rw [h1]; field_simp
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcb : c ≤ b := by
    rw [hc, hb]
    exact inv_anti₀ (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt (by linarith))
  have h4 : q * c * c ≤ q * c * b := mul_le_mul_of_nonneg_left hcb (mul_nonneg hq.le hc0)
  have h5 : 2 / (1 + q) = 2 * c ^ 2 := by rw [h1]; ring
  rw [h5]
  nlinarith

theorem lnorm_drop_le [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Full (X k)) (i : κ)
    (hκ : 1 < Fintype.card κ) :
    lnorm (lavg X - wcat (dropAmp i) X) ≤ √(2 / Fintype.card κ) := by
  set c : ℝ := (√(Fintype.card κ : ℝ))⁻¹ with hc
  have e : lavg X - wcat (dropAmp i) X = lcat fun k => (c - dropAmp i k) • X k := by
    ext p : 1
    simp only [lavg, wcat, lcat, Pi.sub_apply, Pi.smul_apply, sub_smul, ← hc]
  have hcard := card_ne_add_one i
  have hq : (0 : ℝ) < Fintype.card {j : κ // j ≠ i} := by
    have : (1 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
    linarith
  rw [lnorm, e, lsq_lcat]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k, lsq ((c - dropAmp i k) • X k) ≤ ∑ k, (c - dropAmp i k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [lsq_rsmul]
        exact mul_le_of_le_one_right (sq_nonneg _) (hX k).lsq_le
    _ = c ^ 2 + Fintype.card {j : κ // j ≠ i} *
          (c - (√(Fintype.card {j : κ // j ≠ i} : ℝ))⁻¹) ^ 2 := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i, dropAmp_self, sub_zero]
        simp only [dropAmp_ne]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 / (1 + Fintype.card {j : κ // j ≠ i}) :=
        amp_bound hq (by rw [hc, hcard]) rfl
    _ = 2 / Fintype.card κ := by rw [hcard]

/-- The test list is Lipschitz in the full list it is built from. -/
theorem lnorm_testList_sub_le {Y Y' : ι → Mat d} (hY : Full Y) (hY' : Full Y') (B : UMat d) :
    lnorm (testList Y B - testList Y' B) ≤ 3 * lnorm (Y - Y') := by
  have hr := lnorm_nonneg (Y - Y')
  have h2 := lnorm_lmul_sub_le (X := Y) (Y' := Y') hY'.bdd hY.bdd
  have h3 := lnorm_lmul_sub_le (X := lmul Y Y) (Y' := Y') (hY'.lmul hY').bdd hY.bdd
  have hQ := Full.pairQ B
  have h4 := lnorm_lmul_sub_le (X := Y) (Y' := pairQ B) hY'.bdd hQ.bdd
  have h5 := lnorm_lmul_sub_le (X := lmul Y (pairQ B)) (Y' := Y') (hY'.lmul hQ).bdd hY.bdd
  rw [sub_self, lnorm_zero, add_zero] at h4
  exact lnorm_lmix4_sub_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem cov_testList_congr {Y : ι → Mat d} {Y' : κ → Mat d} (h : cov Y = cov Y') (B : UMat d) :
    cov (testList Y B) = cov (testList Y' B) := by
  have h2 := cov_lmul_congr h h
  have h3 := cov_lmul_congr h2 h
  have h4 := cov_lmul_congr (cov_lmul_congr h (rfl : cov (pairQ B) = cov (pairQ B))) h
  simp only [testList, lmix4, cov_rsmul, cov_sum, h, h2, h3, h4]

/-- The omission estimate. -/
theorem drop_close [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Full (X k)) (B : UMat d)
    (i : κ) (hκ : 1 < Fintype.card κ) :
    lnorm (testList (lavg X) B - testList (wcat (dropAmp i) X) B)
      ≤ 3 * √(2 / Fintype.card κ) := by
  have hne : Nonempty κ := ⟨i⟩
  exact (lnorm_testList_sub_le (Full.lavg hX) (full_drop hX i hκ) B).trans
    (mul_le_mul_of_nonneg_left (lnorm_drop_le hX i hκ) (by norm_num))

end

end GroupApproximation.TwoTapes
