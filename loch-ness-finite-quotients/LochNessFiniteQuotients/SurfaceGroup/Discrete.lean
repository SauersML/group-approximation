/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.AxisLine

/-!
# The group of the surface acts properly discontinuously

After the shift `z ↦ z + 1 / 2` all letters are Moebius maps with integer entries. If such a map
carries a point of a compact set to a point of a compact set, then its entries are bounded. So there
are only finitely many of them.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set

/-! ### Entries -/

/-- `γ` is the map `z ↦ (a z + b) / (c z + d)`. -/
structure IsMob (γ : Plane ≃ₜ Plane) (a b c d : ℝ) : Prop where
  det : a * d - b * c = 1
  im : ∀ z, (γ z).1.2 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) = z.1.2
  re : ∀ z, (γ z).1.1 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) =
    (a * z.1.1 + b) * (c * z.1.1 + d) + a * c * z.1.2 ^ 2

theorem isMob_mob {a b c d : ℝ} (h : a * d - b * c = 1) : IsMob (mob a b c d h) a b c d :=
  ⟨h, fun z => div_mul_cancel₀ _ (den_pos h z.1.1 z.2).ne',
    fun z => div_mul_cancel₀ _ (den_pos h z.1.1 z.2).ne'⟩

theorem isMob_inv {a b c d : ℝ} (h : a * d - b * c = 1) :
    IsMob (mob a b c d h)⁻¹ d (-b) (-c) a := by
  have h' : d * a - -b * -c = 1 := by linear_combination h
  exact ⟨h', fun z => div_mul_cancel₀ _ (den_pos h' z.1.1 z.2).ne',
    fun z => div_mul_cancel₀ _ (den_pos h' z.1.1 z.2).ne'⟩

theorem isMob_one : IsMob 1 1 0 0 1 := by
  refine ⟨by norm_num, fun z => ?_, fun z => ?_⟩
  · change z.1.2 * _ = z.1.2
    ring
  · change z.1.1 * _ = _
    ring

theorem IsMob.congr {γ : Plane ≃ₜ Plane} {a b c d a' b' c' d' : ℝ} (h : IsMob γ a b c d)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') : IsMob γ a' b' c' d' := by
  subst ha hb hc hd
  exact h

/-- The entries determine the map. -/
theorem IsMob.unique {γ γ' : Plane ≃ₜ Plane} {a b c d : ℝ} (h : IsMob γ a b c d)
    (h' : IsMob γ' a b c d) : γ = γ' := by
  refine Homeomorph.ext fun z => Subtype.ext (Prod.ext ?_ ?_)
  · exact mul_right_cancel₀ (den_pos h.det z.1.1 z.2).ne' ((h.re z).trans (h'.re z).symm)
  · exact mul_right_cancel₀ (den_pos h.det z.1.1 z.2).ne' ((h.im z).trans (h'.im z).symm)

theorem comp_aux {a b c d a' b' c' d' u v U V M U' V' M' : ℝ} (h : a' * d' - b' * c' = 1)
    (hM : M = (c' * u + d') ^ 2 + (c' * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a' * u + b') * (c' * u + d') + a' * c' * v ^ 2) (hV : V * M = v)
    (hM' : M' = (c * U + d) ^ 2 + (c * V) ^ 2)
    (hU' : U' * M' = (a * U + b) * (c * U + d) + a * c * V ^ 2) (hV' : V' * M' = V) :
    V' * (((c * a' + d * c') * u + (c * b' + d * d')) ^ 2 + ((c * a' + d * c') * v) ^ 2) = v ∧
      U' * (((c * a' + d * c') * u + (c * b' + d * d')) ^ 2 + ((c * a' + d * c') * v) ^ 2) =
        ((a * a' + b * c') * u + (a * b' + b * d')) *
          ((c * a' + d * c') * u + (c * b' + d * d')) +
        (a * a' + b * c') * (c * a' + d * c') * v ^ 2 := by
  -- a row `r, s` of the outer matrix
  have k : ∀ r s : ℝ, (r * U + s) * M = ((r * a' + s * c') * u + (r * b' + s * d')) *
      (c' * u + d') + (r * a' + s * c') * c' * v ^ 2 := by
    intro r s
    linear_combination r * hU + s * hM
  have e : ((c * a' + d * c') * u + (c * b' + d * d')) ^ 2 + ((c * a' + d * c') * v) ^ 2 =
      M' * M := by
    apply mul_right_cancel₀ hM0
    have l : M' * M * M = ((c * U + d) * M) ^ 2 + (c * (V * M)) ^ 2 := by
      rw [hM']
      ring
    rw [l, k, hV, hM]
    linear_combination ((c * v) ^ 2 * (a' * d' - b' * c' + 1)) * h
  rw [e]
  constructor
  · rw [← mul_assoc, hV', hV]
  · rw [← mul_assoc, hU']
    apply mul_right_cancel₀ hM0
    have l : ((a * U + b) * (c * U + d) + a * c * V ^ 2) * M * M =
        ((a * U + b) * M) * ((c * U + d) * M) + a * c * (V * M) ^ 2 := by ring
    rw [l, k, k, hV, hM]
    linear_combination (-(a * c * v ^ 2) * (a' * d' - b' * c' + 1)) * h

theorem IsMob.comp {γ γ' : Plane ≃ₜ Plane} {a b c d a' b' c' d' : ℝ} (h : IsMob γ a b c d)
    (h' : IsMob γ' a' b' c' d') : IsMob (γ * γ') (a * a' + b * c') (a * b' + b * d')
      (c * a' + d * c') (c * b' + d * d') := by
  have k := fun z : Plane => comp_aux h'.det rfl (den_pos h'.det z.1.1 z.2).ne' (h'.re z) (h'.im z)
    rfl (h.re (γ' z)) (h.im (γ' z))
  refine ⟨?_, fun z => (k z).1, fun z => (k z).2⟩
  linear_combination (a' * d' - b' * c') * h.det + h'.det

/-- The size of the image point. -/
theorem norm_aux {a b c d u v U V M : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v) :
    (U ^ 2 + V ^ 2) * M = (a * u + b) ^ 2 + (a * v) ^ 2 := by
  apply mul_right_cancel₀ hM0
  have l : (U ^ 2 + V ^ 2) * M * M = (U * M) ^ 2 + (V * M) ^ 2 := by ring
  rw [l, hU, hV, hM]
  linear_combination (-v ^ 2 * (a * d - b * c + 1)) * h

/-! ### Integer entries -/

/-- `γ` has integer entries after the shift by `1 / 2`. -/
def IsIntegral (γ : Plane ≃ₜ Plane) : Prop :=
  ∃ a b c d : ℤ, IsMob γ (a - c / 2) (b + (a - d) / 2 - c / 4) c (d + c / 2)

theorem isIntegral_letter (i : Letter) : IsIntegral (letterMap i) := by
  cases i with
  | turn j h =>
    refine ⟨2 * j + 1, -2 * j ^ 2 - 2 * j - 1, 2, -2 * j - 1, ?_⟩
    refine (isMob_mob _ : IsMob (halfTurn j) _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring
  | par =>
    refine ⟨-1, 1, -4, 3, ?_⟩
    refine (isMob_mob _ : IsMob parabolic _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | parInv =>
    refine ⟨3, -1, 4, -1, ?_⟩
    refine (isMob_inv _ : IsMob parabolic⁻¹ _ _ _ _).congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num

theorem IsIntegral.mul {γ γ' : Plane ≃ₜ Plane} (h : IsIntegral γ) (h' : IsIntegral γ') :
    IsIntegral (γ * γ') := by
  obtain ⟨a, b, c, d, h⟩ := h
  obtain ⟨a', b', c', d', h'⟩ := h'
  refine ⟨a * a' + b * c', a * b' + b * d', c * a' + d * c', c * b' + d * d', ?_⟩
  refine (h.comp h').congr ?_ ?_ ?_ ?_ <;> push_cast <;> ring

theorem isIntegral_of_word {n : ℕ} {γ : Plane ≃ₜ Plane} (h : Word letters n γ) : IsIntegral γ := by
  induction h with
  | nil =>
    refine ⟨1, 0, 0, 1, ?_⟩
    refine isMob_one.congr ?_ ?_ ?_ ?_ <;> push_cast <;> norm_num
  | cons i n γ _ ih => exact (isIntegral_letter i).mul ih

theorem isIntegral_of_mem {γ : Plane ≃ₜ Plane} (h : γ ∈ surfaceGroup) : IsIntegral γ := by
  obtain ⟨n, hn⟩ := h
  exact isIntegral_of_word hn

/-! ### Bounds -/

theorem exists_bound {K : Set Plane} (hK : IsCompact K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z ∈ K, |z.1.1| ≤ R ∧ z.1.2 ≤ R ∧ 1 ≤ R * z.1.2 := by
  have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
  have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hv.inv₀ fun z => z.2.ne').continuousOn
  refine ⟨max 1 (max A (max B C)), le_max_left _ _, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · have h := hA z hz
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h := (le_abs_self _).trans (hB z hz)
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have h := (le_abs_self _).trans (hC z hz)
    have h1 : (z.1.2)⁻¹ ≤ max 1 (max A (max B C)) :=
      h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 := mul_le_mul_of_nonneg_right h1 z.2.le
    rwa [inv_mul_cancel₀ z.2.ne'] at h2

theorem abs_le_of_sq {x B : ℝ} (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) : |x| ≤ B :=
  abs_le_of_sq_le_sq h hB

/-- From a bound for `|c v|` and `|c u + d|` to one for `|c|` and `|d|`. -/
theorem row_bound {c d u v R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (hu : |u| ≤ R) (hv0 : 0 < v)
    (hv : 1 ≤ R * v) (h : (c * u + d) ^ 2 + (c * v) ^ 2 ≤ B ^ 2) :
    |c| ≤ R * B ∧ |d| ≤ B + R * B * R := by
  have h1 : |c * v| ≤ B := abs_le_of_sq hB (by nlinarith [sq_nonneg (c * u + d)])
  have h2 : |c * u + d| ≤ B := abs_le_of_sq hB (by nlinarith [sq_nonneg (c * v)])
  have h3 : |c| ≤ R * B := by
    rw [abs_mul, abs_of_pos hv0] at h1
    have h4 := mul_le_mul_of_nonneg_left hv (abs_nonneg c)
    have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ R)
    linarith
  refine ⟨h3, ?_⟩
  have h6 : |c * u| ≤ R * B * R := by
    rw [abs_mul]
    exact mul_le_mul h3 hu (abs_nonneg u) (mul_nonneg (by linarith) hB)
  rw [abs_le] at h2 h6 ⊢
  constructor <;> linarith [h2.1, h2.2, h6.1, h6.2]

theorem entries_bound {γ : Plane ≃ₜ Plane} {a b c d R : ℝ} (h : IsMob γ a b c d) (hR : 1 ≤ R)
    {z : Plane} (hz : |z.1.1| ≤ R ∧ z.1.2 ≤ R ∧ 1 ≤ R * z.1.2)
    (hw : |(γ z).1.1| ≤ R ∧ (γ z).1.2 ≤ R ∧ 1 ≤ R * (γ z).1.2) :
    ∃ T : ℝ, T = 4 * R ^ 4 ∧ |a| ≤ T ∧ |b| ≤ T ∧ |c| ≤ T ∧ |d| ≤ T := by
  have hM := den_pos h.det z.1.1 z.2
  have hV := (γ z).2
  have hn := norm_aux h.det rfl hM.ne' (h.re z) (h.im z)
  have him := h.im z
  generalize hMe : (c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2 = M at hM hn him
  have m1 : M ≤ R ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hw.2.2 hM.le
    have h2 : R * ((γ z).1.2 * M) ≤ R * R := by
      rw [him]
      exact mul_le_mul_of_nonneg_left hz.2.1 (by linarith)
    nlinarith
  have m2 : (γ z).1.1 ^ 2 + (γ z).1.2 ^ 2 ≤ 2 * R ^ 2 := by
    have h1 : (γ z).1.1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2
    have h2 : (γ z).1.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hV.le hw.2.1 2
    linarith
  have m3 : (a * z.1.1 + b) ^ 2 + (a * z.1.2) ^ 2 ≤ (2 * R ^ 2) ^ 2 := by
    rw [← hn]
    have h1 := mul_le_mul m2 m1 hM.le (by positivity)
    nlinarith [sq_nonneg (R ^ 2)]
  obtain ⟨c1, c2⟩ := row_bound (c := c) (d := d) (B := R) hR (by linarith) hz.1 z.2 hz.2.2
    (by rw [hMe]; exact m1)
  obtain ⟨a1, a2⟩ := row_bound (c := a) (d := b) (B := 2 * R ^ 2) hR (by positivity) hz.1 z.2
    hz.2.2 m3
  have p1 : R ≤ R ^ 4 := le_self_pow₀ hR (by norm_num)
  have p2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have p3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have p4 : 0 ≤ R ^ 4 := by positivity
  refine ⟨4 * R ^ 4, rfl, a1.trans ?_, a2.trans ?_, c1.trans ?_, c2.trans ?_⟩ <;> nlinarith

/-- **The action is properly discontinuous.** -/
instance : ProperlyDiscontinuousSMul surfaceGroup Plane where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨R, hR, hb⟩ := exists_bound (hK.union hL)
    have hi : ∀ γ : surfaceGroup, ∃ a b c d : ℤ,
        IsMob γ.1 (a - c / 2) (b + (a - d) / 2 - c / 4) c (d + c / 2) :=
      fun γ => isIntegral_of_mem γ.2
    choose a b c d h using hi
    obtain ⟨N, hN⟩ : ∃ N : ℤ, 16 * R ^ 4 ≤ (N : ℝ) := ⟨⌈16 * R ^ 4⌉, Int.le_ceil _⟩
    let p : surfaceGroup → ℤ × ℤ × ℤ × ℤ := fun γ => (a γ, b γ, c γ, d γ)
    have hp : Function.Injective p := by
      intro γ γ' e
      obtain ⟨e1, e2, e3, e4⟩ : a γ = a γ' ∧ b γ = b γ' ∧ c γ = c γ' ∧ d γ = d γ' := by
        simpa [p] using e
      have h' := h γ'
      rw [← e1, ← e2, ← e3, ← e4] at h'
      exact Subtype.ext ((h γ).unique h')
    have hbox : (Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N).Finite :=
      (finite_Icc _ _).prod ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _)))
    refine (hbox.preimage hp.injOn).subset ?_
    intro γ hγ
    obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := hγ
    obtain ⟨T, hT, t1, t2, t3, t4⟩ :=
      entries_bound (h γ) hR (hb z (Or.inl hz)) (hb _ (Or.inr hw))
    have key : ∀ x : ℤ, |(x : ℝ)| ≤ 4 * T → x ∈ Icc (-N) N := by
      intro x hx
      have h1 : |(x : ℝ)| ≤ N := hx.trans (by rw [hT]; linarith)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
    rw [abs_le] at t1 t2 t3 t4
    refine ⟨key (a γ) (abs_le.2 ⟨?_, ?_⟩), key (b γ) (abs_le.2 ⟨?_, ?_⟩),
      key (c γ) (abs_le.2 ⟨?_, ?_⟩), key (d γ) (abs_le.2 ⟨?_, ?_⟩)⟩ <;>
      linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

end LochNessFiniteQuotients.PingPong
