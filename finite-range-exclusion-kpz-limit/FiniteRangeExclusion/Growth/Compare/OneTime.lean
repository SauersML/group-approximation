/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.GoodPart
public import FiniteRangeExclusion.Growth.Compare.RestBound

/-!
# The comparison at one time

In a window with given surroundings, the product of the sum of the increments of `F` and of the sum
of the increments of `e^(δ R) G` is at most a constant times the sum of the products over the same
flip, plus the product of the sum for `F` with the sum of the remainders.  The remainders are small
in the mean square, so the last product is at most a small multiple of the two energies.  This
proves `OneTime`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

open Growth.Quiet

theorem mul_le_sq_add_sq {t : ℝ≥0∞} (h0 : t ≠ 0) (ht : t ≠ ∞) (a b : ℝ≥0∞) :
    a * b ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by
  have h1 : t⁻¹ * t = 1 := ENNReal.inv_mul_cancel h0 ht
  calc a * b = t⁻¹ * t * (a * b) := by rw [h1, one_mul]
    _ = t⁻¹ * (t * a * b) := by ring
    _ ≤ t⁻¹ * ((t * a) ^ 2 + b ^ 2) := by
        refine mul_le_mul_right (le_trans ?_ (two_mul_le (t * a) b)) _
        rw [two_mul]
        exact le_self_add
    _ = t⁻¹ * t * (t * a ^ 2) + t⁻¹ * b ^ 2 := by ring
    _ = t * a ^ 2 + t⁻¹ * b ^ 2 := by rw [h1, one_mul]

section Window

variable {V Ω : Type*} [DecidableEq V] {ht : Ω → V → ℤ} {W : Finset V} {h : Ω}

theorem winSum_mono {φ ψ : Flip ht → ℝ≥0∞}
    (hφ : ∀ e : Flip ht, e.site ∈ W → AgreeOff ht W h e.lo → φ e ≤ ψ e) :
    winSum ht W h φ ≤ winSum ht W h ψ := by
  rw [winSum, winSum]
  refine ENNReal.tsum_le_tsum fun e ↦ ?_
  split_ifs with he
  · exact hφ e he.1 he.2
  · exact le_rfl

theorem winSum_add (φ ψ : Flip ht → ℝ≥0∞) :
    winSum ht W h (fun e ↦ φ e + ψ e) = winSum ht W h φ + winSum ht W h ψ := by
  rw [winSum, winSum, winSum, ← ENNReal.tsum_add]
  refine tsum_congr fun e ↦ ?_
  split_ifs
  · rfl
  · rw [add_zero]

theorem winSum_mul_right (φ : Flip ht → ℝ≥0∞) (c : ℝ≥0∞) :
    winSum ht W h (fun e ↦ φ e * c) = winSum ht W h φ * c := by
  rw [winSum, winSum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun e ↦ ?_
  split_ifs
  · rfl
  · rw [zero_mul]

theorem winSum_mul_left (c : ℝ≥0∞) (φ : Flip ht → ℝ≥0∞) :
    winSum ht W h (fun e ↦ c * φ e) = c * winSum ht W h φ := by
  rw [mul_comm, ← winSum_mul_right]
  congr 1
  exact funext fun e ↦ mul_comm _ _

/-- A product of two sums is at most a small multiple of the one sum of squares plus a large
multiple of the other. -/
theorem winSum_mul_le {M t : ℝ≥0∞} (hM : winSum ht W h (fun _ ↦ 1) ≤ M) (h0 : t ≠ 0) (h1 : t ≠ ∞)
    (φ ψ : Flip ht → ℝ≥0∞) :
    winSum ht W h φ * winSum ht W h ψ ≤
      t * M * winSum ht W h (fun e ↦ φ e ^ 2) + t⁻¹ * M * winSum ht W h fun e ↦ ψ e ^ 2 := by
  calc winSum ht W h φ * winSum ht W h ψ
      = winSum ht W h (fun e ↦ winSum ht W h fun e' ↦ φ e * ψ e') := by
        rw [← winSum_mul_right]
        congr 1
        exact funext fun e ↦ (winSum_mul_left (φ e) ψ).symm
    _ ≤ winSum ht W h (fun e ↦ winSum ht W h fun e' ↦ t * φ e ^ 2 * 1 + t⁻¹ * ψ e' ^ 2) :=
        winSum_mono fun e _ _ ↦ winSum_mono fun e' _ _ ↦ by
          rw [mul_one]
          exact mul_le_sq_add_sq h0 h1 _ _
    _ = winSum ht W h (fun e ↦ t * φ e ^ 2 * winSum ht W h (fun _ ↦ 1) +
          1 * (t⁻¹ * winSum ht W h fun e' ↦ ψ e' ^ 2)) := by
        congr 1
        funext e
        rw [winSum_add, winSum_mul_left (t * φ e ^ 2) fun _ ↦ 1,
          winSum_mul_left t⁻¹ fun e' ↦ ψ e' ^ 2, one_mul]
    _ = t * winSum ht W h (fun _ ↦ 1) * winSum ht W h (fun e ↦ φ e ^ 2) +
          t⁻¹ * winSum ht W h (fun _ ↦ 1) * winSum ht W h fun e ↦ ψ e ^ 2 := by
        rw [winSum_add, winSum_mul_right (fun e ↦ t * φ e ^ 2),
          winSum_mul_left t fun e ↦ φ e ^ 2,
          winSum_mul_right (fun _ ↦ 1) (t⁻¹ * winSum ht W h fun e' ↦ ψ e' ^ 2)]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_left (mul_le_mul_right hM _) _)
        (mul_le_mul_left (mul_le_mul_right hM _) _)

/-- Flips in the same window with the same surroundings that are pairwise comparable. -/
theorem winSum_mul_winSum_le {M c : ℝ≥0∞} (hM : winSum ht W h (fun _ ↦ 1) ≤ M)
    (φ ψ r : Flip ht → ℝ≥0∞) (hψ : ∀ e e' : Flip ht, e.site ∈ W → e'.site ∈ W →
      AgreeOff ht W h e.lo → AgreeOff ht W h e'.lo → ψ e' ≤ c * ψ e + r e') :
    winSum ht W h φ * winSum ht W h ψ ≤
      M * c * winSum ht W h (fun e ↦ φ e * ψ e) + winSum ht W h φ * winSum ht W h r := by
  calc winSum ht W h φ * winSum ht W h ψ = winSum ht W h (fun e ↦ φ e * winSum ht W h ψ) :=
        (winSum_mul_right φ _).symm
    _ ≤ winSum ht W h (fun e ↦ M * c * (φ e * ψ e) + φ e * winSum ht W h r) := by
        refine winSum_mono fun e he heh ↦ ?_
        have h1 : winSum ht W h ψ ≤ M * (c * ψ e) + winSum ht W h r := by
          calc winSum ht W h ψ ≤ winSum ht W h (fun e' ↦ 1 * (c * ψ e) + r e') :=
                winSum_mono fun e' he' heh' ↦ by
                  rw [one_mul]
                  exact hψ e e' he he' heh heh'
            _ = winSum ht W h (fun _ ↦ 1) * (c * ψ e) + winSum ht W h r := by
                rw [winSum_add, winSum_mul_right fun _ ↦ 1]
            _ ≤ _ := add_le_add (mul_le_mul_left hM _) le_rfl
        calc φ e * winSum ht W h ψ ≤ φ e * (M * (c * ψ e) + winSum ht W h r) :=
              mul_le_mul_right h1 _
          _ = _ := by ring
    _ = _ := by rw [winSum_add, winSum_mul_left, winSum_mul_right]

end Window

variable {V Ω I ι : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype ι]
  {adj : V → V → Prop} {ht : Ω → V → ℤ} {R : Rings Ω I} {supp : I → Finset V}
  {adm : Finset V → Prop} {ν : Ω → ℝ≥0∞}

/-- The remainder splits into the admissible blocks and the others. -/
theorem rest_split (δ : ℝ) (K : ℕ) (W : Finset V) (G : Ω → ℝ) (e : Flip ht) :
    rest adj supp R δ K (fun _ ↦ True) W G e =
      rest adj supp R δ K adm W G e + rest adj supp R δ K (fun B ↦ ¬ adm B) W G e := by
  classical
  rw [rest, rest, rest, mean, mean, mean, ← ringMean_add]
  refine ringMean_congr fun l ↦ ?_
  by_cases h1 : Good adj supp K W l
  · have h2 : ∀ p : Prop, ¬ (p ∧ ¬ Good adj supp K W l) := fun p h ↦ h.2 h1
    rw [if_neg (h2 _), if_neg (h2 _), if_neg (h2 _), add_zero]
  · by_cases h3 : adm (block adj supp W l)
    · have h4 : ¬ (¬ adm (block adj supp W l) ∧ ¬ Good adj supp K W l) := fun h ↦ h.1 h3
      have h5 : adm (block adj supp W l) ∧ ¬ Good adj supp K W l := ⟨h3, h1⟩
      have h6 : True ∧ ¬ Good adj supp K W l := ⟨trivial, h1⟩
      rw [if_pos h6, if_pos h5, if_neg h4, add_zero]
    · have h4 : ¬ adm (block adj supp W l) ∧ ¬ Good adj supp K W l := ⟨h3, h1⟩
      have h5 : ¬ (adm (block adj supp W l) ∧ ¬ Good adj supp K W l) := fun h ↦ h3 h.1
      have h6 : True ∧ ¬ Good adj supp K W l := ⟨trivial, h1⟩
      rw [if_pos h6, if_neg h5, if_pos h4, zero_add]

omit [Fintype V] in
/-- Summed over all windows and starts, a sum over the flips in the window counts each flip at most
`L` times. -/
theorem sum_classes_le {W : ι → Finset V} {M L : ℕ} (hW : FewFlips ht W ν M L) {S : Finset V}
    (hS : ∀ x, W x ⊆ S) (φ : Flip ht → ℝ≥0∞) :
    ∑ x, ∑' h, ν h * winSum ht (W x) h φ ≤
      L * ∑' e : Flip ht, if e.site ∈ S then ν e.lo * φ e else 0 := by
  classical
  have h1 : ∀ x, ∑' h, ν h * winSum ht (W x) h φ = ∑' e : Flip ht, φ e *
      if e.site ∈ W x then ∑' h, (if AgreeOff ht (W x) h e.lo then ν h else 0) else 0 := by
    intro x
    calc ∑' h, ν h * winSum ht (W x) h φ
        = ∑' h, ∑' e : Flip ht, ν h *
            if e.site ∈ W x ∧ AgreeOff ht (W x) h e.lo then φ e else 0 :=
          tsum_congr fun h ↦ by rw [winSum, ENNReal.tsum_mul_left]
      _ = ∑' e : Flip ht, ∑' h, ν h *
            if e.site ∈ W x ∧ AgreeOff ht (W x) h e.lo then φ e else 0 := ENNReal.tsum_comm
      _ = _ := by
          refine tsum_congr fun e ↦ ?_
          by_cases he : e.site ∈ W x
          · rw [if_pos he, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun h ↦ ?_
            by_cases h2 : AgreeOff ht (W x) h e.lo
            · have h3 : e.site ∈ W x ∧ AgreeOff ht (W x) h e.lo := ⟨he, h2⟩
              rw [if_pos h3, if_pos h2, mul_comm]
            · have h3 : ¬ (e.site ∈ W x ∧ AgreeOff ht (W x) h e.lo) := fun h4 ↦ h2 h4.2
              rw [if_neg h3, if_neg h2, mul_zero, mul_zero]
          · rw [if_neg he, mul_zero]
            refine ENNReal.tsum_eq_zero.2 fun h ↦ ?_
            have h3 : ¬ (e.site ∈ W x ∧ AgreeOff ht (W x) h e.lo) := fun h4 ↦ he h4.1
            rw [if_neg h3, mul_zero]
  calc ∑ x, ∑' h, ν h * winSum ht (W x) h φ
      = ∑' e : Flip ht, φ e * ∑ x, if e.site ∈ W x then
          ∑' h, (if AgreeOff ht (W x) h e.lo then ν h else 0) else 0 := by
        rw [Finset.sum_congr rfl fun x _ ↦ h1 x,
          ← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
        refine tsum_congr fun e ↦ ?_
        rw [ENNReal.tsum_mul_left, tsum_fintype]
    _ ≤ ∑' e : Flip ht, L * if e.site ∈ S then ν e.lo * φ e else 0 := by
        refine ENNReal.tsum_le_tsum fun e ↦ ?_
        by_cases he : e.site ∈ S
        · rw [if_pos he]
          refine (mul_le_mul_right (hW.classes e) _).trans (le_of_eq ?_)
          ring
        · rw [Finset.sum_eq_zero, mul_zero]
          · exact zero_le
          · intro x _
            have h2 : e.site ∉ W x := fun h ↦ he (hS x h)
            exact if_neg h2
    _ = L * ∑' e : Flip ht, if e.site ∈ S then ν e.lo * φ e else 0 := ENNReal.tsum_mul_left

omit [Fintype V] in
theorem jump_le_one {F : Ω → ℝ} (hF : UnitMono ht F) (e : Flip ht) : e.jump F ≤ 1 := by
  rw [Flip.jump, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [hF.le_one e.hi, hF.nonneg e.lo]

/-- **The comparison at one time.** -/
theorem oneTime (hh : IsHeights adj ht) (hR : IsLocal adj ht R supp) (W : ι → Finset V)
    (S : Finset V) : OneTime adj ht R supp adm W S ν := by
  intro δ q C τ n₁ K M L N ε hδ hq hq1 hC hτ hWS hS hconn hW hν hη F G hF hG hε
  obtain ⟨t, ht'⟩ : ∃ t, t = ENNReal.ofReal τ := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by
    rw [ht']
    exact (ENNReal.ofReal_pos.2 hτ).ne'
  have ht1 : t ≠ ∞ := by
    rw [ht']
    exact ENNReal.ofReal_ne_top
  have hτ2 : ENNReal.ofReal (τ ^ 2) = t * t := by rw [ENNReal.ofReal_pow hτ.le, sq, ht']
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (((K + n₁ : ℕ) / q) ^ n₁) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = R.semi δ G := ⟨_, rfl⟩
  have h1 : ∀ x h, winSum ht (W x) h (fun e ↦ e.jump F) * winSum ht (W x) h (fun e ↦ e.jump P) ≤
      M * c * winSum ht (W x) h (fun e ↦ e.jump F * e.jump P) +
        (t * M * winSum ht (W x) h (fun e ↦ e.jump F ^ 2) +
          t⁻¹ * M * winSum ht (W x) h (fun e ↦ rest adj supp R δ K adm (W x) G e ^ 2) +
          M * winSum ht (W x) h fun e ↦ rest adj supp R δ K (fun B ↦ ¬ adm B) (W x) G e) := by
    intro x h
    refine (winSum_mul_winSum_le (hW.count x h) (fun e ↦ e.jump F) (fun e ↦ e.jump P)
      (fun e ↦ rest adj supp R δ K (fun _ ↦ True) (W x) G e) (c := c)
      fun e e' he he' heh heh' ↦ ?_).trans (add_le_add le_rfl ?_)
    · rw [hP, hc]
      exact goodPart hh hR δ q n₁ K (W x) hδ hq hq1 (hconn x) G hG e e' he he' (heh.symm.trans heh')
    · simp only [rest_split (adm := adm)]
      rw [winSum_add, mul_add]
      refine add_le_add (winSum_mul_le (hW.count x h) ht0 ht1 _ _) (mul_le_mul_left ?_ _)
      exact (winSum_mono fun e _ _ ↦ jump_le_one hF e).trans (hW.count x h)
  have h2 : ∀ (f₁ f₂ f₃ f₄ : ι → Ω → ℝ≥0∞) (a₁ a₂ a₃ a₄ : ℝ≥0∞),
      ∑ x, ∑' h, ν h * (a₁ * f₁ x h + (a₂ * f₂ x h + a₃ * f₃ x h + a₄ * f₄ x h)) =
        a₁ * ∑ x, ∑' h, ν h * f₁ x h + (a₂ * ∑ x, ∑' h, ν h * f₂ x h +
          a₃ * ∑ x, ∑' h, ν h * f₃ x h + a₄ * ∑ x, ∑' h, ν h * f₄ x h) := by
    intro f₁ f₂ f₃ f₄ a₁ a₂ a₃ a₄
    simp only [Finset.mul_sum, ← ENNReal.tsum_mul_left, ← Finset.sum_add_distrib,
      ← ENNReal.tsum_add]
    exact Finset.sum_congr rfl fun x _ ↦ tsum_congr fun h ↦ by ring
  have h3 : ∑ x, ∑' h, ν h * winSum ht (W x) h (fun e ↦ e.jump F ^ 2) ≤ L * energy ht ν S F F := by
    refine (sum_classes_le hW hWS _).trans (le_of_eq ?_)
    rw [energy]
    simp only [sq]
  rw [← hP, ← hc, ← ht']
  calc ∑ x, ∑' h, ν h * (winSum ht (W x) h (fun e ↦ e.jump F) *
        winSum ht (W x) h (fun e ↦ e.jump P))
      ≤ _ := Finset.sum_le_sum fun x _ ↦ ENNReal.tsum_le_tsum fun h ↦ mul_le_mul_right (h1 x h) _
    _ = _ := h2 _ _ _ _ _ _ _ _
    _ ≤ M * c * (L * energy ht ν S F P) + (t * M * (L * energy ht ν S F F) +
          t⁻¹ * M * (M * ENNReal.ofReal (Real.exp (δ * C)) * (t * t) * energy ht ν S G G) +
          M * ε) := by
        refine add_le_add (mul_le_mul_right (sum_classes_le hW hWS _) _)
          (add_le_add (add_le_add (mul_le_mul_right h3 _) (mul_le_mul_right ?_ _))
            (mul_le_mul_right hε _))
        rw [← hτ2]
        exact restBound hh hR W S δ C K M L N _ hδ hC hS hW hν hη G hG
    _ = M * L * c * energy ht ν S F P + (t * M * (L * energy ht ν S F F) +
          t⁻¹ * t * (t * M * (M * ENNReal.ofReal (Real.exp (δ * C)) * energy ht ν S G G)) +
          M * ε) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel ht0 ht1, one_mul]
        ring

end FiniteRangeExclusion.Growth.Compare
