import Mathlib
import GroupApproximation.Aspherical.WeakContractible
import GroupApproximation.Aspherical.Lifts

/-!
# Trivial homotopy groups and the extension of maps of spheres

If a path connected space has trivial homotopy groups, then every map from the boundary of a cube to it
extends to the cube (`weaklyContractible_of_homotopyGroup`).

The proof uses one formula, the map `wrap` from the cube `[-1, 1]^k` onto the boundary of the cube
`[-1, 1]^(k + 1)`: the point `z` goes to the direction of the vector `(1 - 2 ‖z‖, (1 - ‖z‖) z)`.  It
sends the boundary to one point and is injective elsewhere.  So a map `f` of the boundary of the large
cube gives a loop `f ∘ wrap`, and a homotopy `H` from it to the constant loop is the same as an
extension of `f`: the point `(1 - t) wrap z` goes to `H (t, z)`.
-/

namespace GroupApproximation.Aspherical

open Set Metric Topology
open scoped unitInterval

section Wrap

variable {k : ℕ}

/-- the vector `(1 - 2 ‖z‖, (1 - ‖z‖) z)` -/
noncomputable def wrapVec (z : Fin k → ℝ) : Option (Fin k) → ℝ :=
  fun i => i.elim (1 - 2 * ‖z‖) fun i => (1 - ‖z‖) * z i

/-- the direction of `wrapVec z` -/
noncomputable def wrap (z : Fin k → ℝ) : Option (Fin k) → ℝ := ‖wrapVec z‖⁻¹ • wrapVec z

theorem wrapVec_none (z : Fin k → ℝ) : wrapVec z none = 1 - 2 * ‖z‖ := rfl

theorem wrapVec_some (z : Fin k → ℝ) (i : Fin k) : wrapVec z (some i) = (1 - ‖z‖) * z i := rfl

theorem wrapVec_ne_zero (z : Fin k → ℝ) : wrapVec z ≠ 0 := by
  intro h
  have h1 : 1 - 2 * ‖z‖ = 0 := congrFun h none
  have h2 : z = 0 := by
    funext i
    have h3 : (1 - ‖z‖) * z i = 0 := congrFun h (some i)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact h4
  rw [h2, norm_zero] at h1
  norm_num at h1

theorem continuous_wrapVec : Continuous (wrapVec : (Fin k → ℝ) → Option (Fin k) → ℝ) := by
  refine continuous_pi fun i => ?_
  cases i with
  | none => exact continuous_const.sub (continuous_const.mul continuous_norm)
  | some i => exact (continuous_const.sub continuous_norm).mul (continuous_apply i)

theorem continuous_wrap : Continuous (wrap : (Fin k → ℝ) → Option (Fin k) → ℝ) :=
  (continuous_wrapVec.norm.inv₀ fun z => norm_ne_zero_iff.2 (wrapVec_ne_zero z)).smul
    continuous_wrapVec

theorem wrap_eq_of_smul {z : Fin k → ℝ} {u : Option (Fin k) → ℝ} {l : ℝ} (hl : 0 < l)
    (hu : ‖u‖ = 1) (h : wrapVec z = l • u) : wrap z = u := by
  have h1 : ‖l • u‖ = l := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hl.le]
  rw [wrap, h, h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

theorem norm_wrap (z : Fin k → ℝ) : ‖wrap z‖ = 1 := by
  rw [wrap, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (wrapVec_ne_zero z))

theorem wrap_eq_of_norm {z z' : Fin k → ℝ} (h : ‖z‖ = 1) (h' : ‖z'‖ = 1) : wrap z = wrap z' := by
  have h1 : wrapVec z = wrapVec z' := by
    funext i
    cases i with
    | none => rw [wrapVec_none, wrapVec_none, h, h']
    | some i => rw [wrapVec_some, wrapVec_some, h, h', sub_self, zero_mul, zero_mul]
  rw [wrap, wrap, h1]

/-- `wrap` is injective inside the cube. -/
theorem eq_or_norm_of_wrap_eq {z z' : Fin k → ℝ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (h : wrap z = wrap z') : z = z' ∨ (‖z‖ = 1 ∧ ‖z'‖ = 1) := by
  obtain ⟨a, ha, haz⟩ : ∃ a : ℝ, 0 < a ∧ wrap z = a • wrapVec z :=
    ⟨_, inv_pos.2 (norm_pos_iff.2 (wrapVec_ne_zero z)), rfl⟩
  obtain ⟨b, hb, hbz⟩ : ∃ b : ℝ, 0 < b ∧ wrap z' = b • wrapVec z' :=
    ⟨_, inv_pos.2 (norm_pos_iff.2 (wrapVec_ne_zero z')), rfl⟩
  rw [haz, hbz] at h
  have hr0 := norm_nonneg z
  have hs0 := norm_nonneg z'
  have h1 : a * (1 - 2 * ‖z‖) = b * (1 - 2 * ‖z'‖) := congrFun h none
  have h2 : (a * (1 - ‖z‖)) • z = (b * (1 - ‖z'‖)) • z' := by
    funext i
    have h3 : a * ((1 - ‖z‖) * z i) = b * ((1 - ‖z'‖) * z' i) := congrFun h (some i)
    show a * (1 - ‖z‖) * z i = b * (1 - ‖z'‖) * z' i
    linarith
  have h3 : a * (1 - ‖z‖) * ‖z‖ = b * (1 - ‖z'‖) * ‖z'‖ := by
    have h4 := congrArg norm h2
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg ha.le (sub_nonneg.2 hz)),
      Real.norm_of_nonneg (mul_nonneg hb.le (sub_nonneg.2 hz'))] at h4
  obtain ⟨s, hs⟩ : ∃ s, s = ‖z‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖z'‖ := ⟨_, rfl⟩
  rw [← hs] at h1 h2 h3 hz hr0 ⊢
  rw [← ht] at h1 h2 h3 hz' hs0 ⊢
  have h4 : a * b * ((t - s) * ((1 - s) * (1 - t) + s * t)) = 0 := by
    linear_combination (b * (1 - t) * t) * h1 - (b * (1 - 2 * t)) * h3
  have h5 : (t - s) * ((1 - s) * (1 - t) + s * t) = 0 :=
    (mul_eq_zero.1 h4).resolve_left (mul_pos ha hb).ne'
  rcases mul_eq_zero.1 h5 with h6 | h6
  · have hst : t = s := by linarith
    rw [hst] at h1 h2 h3 ⊢
    by_cases hs1 : s = 1
    · exact Or.inr ⟨hs1, hs1⟩
    · left
      have h7 : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hz hs1)
      have hab : a = b := by
        by_cases h8 : s = 0
        · rw [h8] at h1
          linarith
        · have h9 : (a - b) * ((1 - s) * s) = 0 := by linarith
          have h10 : (1 - s) * s ≠ 0 := mul_ne_zero h7.ne' h8
          linarith [(mul_eq_zero.1 h9).resolve_right h10]
      rw [hab] at h2
      exact smul_right_injective (Fin k → ℝ) (mul_pos hb h7).ne' h2
  · have h7 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hz')
    have h8 : 0 ≤ s * t := mul_nonneg hr0 hs0
    have h9 : s * t = 0 := by linarith
    have h10 : (1 - s) * (1 - t) = 0 := by linarith
    exfalso
    rcases mul_eq_zero.1 h9 with h11 | h11
    · rw [h11] at h1 h10
      have h12 : t = 1 := by linarith
      rw [h12] at h1
      linarith
    · rw [h11] at h1 h10
      have h12 : s = 1 := by linarith
      rw [h12] at h1
      linarith

/-- `wrap` is onto. -/
theorem exists_wrap_eq (hk : 0 < k) {u : Option (Fin k) → ℝ} (hu : ‖u‖ = 1) :
    ∃ z : Fin k → ℝ, ‖z‖ ≤ 1 ∧ wrap z = u := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℝ, ∀ i, w i = u (some i) := ⟨fun i => u (some i), fun _ => rfl⟩
  by_cases hw0 : ‖w‖ = 0
  · have hu0 : ∀ i, u (some i) = 0 := fun i => by
      rw [← hw i, norm_eq_zero.1 hw0]
      rfl
    have h1 : |u none| = 1 := by
      refine le_antisymm ((norm_le_iff_abs zero_le_one).1 hu.le none) ?_
      obtain ⟨i, hi⟩ := (le_norm_iff_abs zero_lt_one).1 hu.ge
      cases i with
      | none => exact hi
      | some i =>
        rw [hu0 i, abs_zero] at hi
        exact absurd hi (not_le.2 zero_lt_one)
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2
    · refine ⟨0, by rw [norm_zero]; exact zero_le_one, wrap_eq_of_smul zero_lt_one hu ?_⟩
      funext i
      rw [one_smul]
      cases i with
      | none =>
        rw [wrapVec_none, norm_zero, h2]
        norm_num
      | some i =>
        rw [wrapVec_some, hu0 i]
        exact mul_zero _
    · have h3 : ‖(fun _ => 1 : Fin k → ℝ)‖ = 1 := by rw [pi_norm_const, norm_one]
      refine ⟨fun _ => 1, h3.le, wrap_eq_of_smul zero_lt_one hu ?_⟩
      funext i
      rw [one_smul]
      cases i with
      | none =>
        rw [wrapVec_none, h3, h2]
        norm_num
      | some i => rw [wrapVec_some, h3, hu0 i, sub_self, zero_mul]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    obtain ⟨a, ha⟩ : ∃ a, a = ‖w‖ := ⟨_, rfl⟩
    rw [← ha] at hpos
    have hcont : ContinuousOn (fun s : ℝ => a * (1 - 2 * s) - u none * (s * (1 - s))) (Icc 0 1) :=
      ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn
    have h0 : (0 : ℝ) ∈ Icc (a * (1 - 2 * (1 : ℝ)) - u none * (1 * (1 - 1)))
        (a * (1 - 2 * (0 : ℝ)) - u none * (0 * (1 - 0))) := by
      constructor <;> linarith
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc' zero_le_one hcont h0
    have hs' : a * (1 - 2 * s) = u none * (s * (1 - s)) := sub_eq_zero.1 hs
    have hs0' : 0 < s := by
      refine lt_of_le_of_ne hs0 fun h => ?_
      rw [← h] at hs'
      linarith
    have hs1' : 0 < 1 - s := by
      refine lt_of_le_of_ne (sub_nonneg.2 hs1) fun h => ?_
      have h1 : s = 1 := by linarith
      rw [h1] at hs'
      linarith
    have hn : ‖(s / a) • w‖ = s := by
      rw [norm_smul, ← ha, Real.norm_of_nonneg (div_nonneg hs0 hpos.le)]
      exact div_mul_cancel₀ s hpos.ne'
    refine ⟨(s / a) • w, hn.le.trans hs1, wrap_eq_of_smul (l := s * (1 - s) / a)
      (div_pos (mul_pos hs0' hs1') hpos) hu ?_⟩
    funext i
    cases i with
    | none =>
      rw [wrapVec_none, hn]
      show 1 - 2 * s = s * (1 - s) / a * u none
      rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
      linarith
    | some i =>
      rw [wrapVec_some, hn]
      show (1 - s) * (s / a * w i) = s * (1 - s) / a * u (some i)
      rw [hw i]
      ring

end Wrap

/-! ## The extension -/

/-- The case of the cube with coordinates `Option (Fin k)`. -/
theorem exists_extension_of_homotopyGroup {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : 0 < k)
    (h : ∀ x : X, Subsingleton (HomotopyGroup.Pi k X x)) (f : (Option (Fin k) → ℝ) → X)
    (hf : ContinuousOn f (sphere 0 1)) :
    ∃ g : (Option (Fin k) → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- coordinates in `[-1, 1]` for the unit cube
  let e : (Fin k → I) → Fin k → ℝ := fun s i => 2 * (s i : ℝ) - 1
  have he : Continuous e := continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  have heb : ∀ s, ‖e s‖ ≤ 1 := fun s => (norm_le_iff_abs zero_le_one).2 fun i => abs_le.2 <| by
    show -1 ≤ 2 * (s i : ℝ) - 1 ∧ 2 * (s i : ℝ) - 1 ≤ 1
    constructor <;> linarith [(s i).2.1, (s i).2.2]
  have hinj : ∀ s s', e s = e s' → s = s' := by
    intro s s' hss
    funext i
    have h1 : 2 * (s i : ℝ) - 1 = 2 * (s' i : ℝ) - 1 := congrFun hss i
    exact Subtype.ext (by linarith)
  have hsurj : ∀ z : Fin k → ℝ, ‖z‖ ≤ 1 → ∃ s, e s = z := by
    intro z hz
    have h1 : ∀ i, -1 ≤ z i ∧ z i ≤ 1 := fun i => abs_le.1 ((norm_le_iff_abs zero_le_one).1 hz i)
    refine ⟨fun i => ⟨(z i + 1) / 2, by linarith [(h1 i).1], by linarith [(h1 i).2]⟩, ?_⟩
    funext i
    show 2 * ((z i + 1) / 2) - 1 = z i
    ring
  have hbd : ∀ s, ‖e s‖ = 1 → s ∈ Cube.boundary (Fin k) := by
    intro s hs
    obtain ⟨i, hi⟩ := (le_norm_iff_abs zero_lt_one).1 hs.ge
    have hi' : 1 ≤ |2 * (s i : ℝ) - 1| := hi
    refine ⟨i, ?_⟩
    rcases le_abs.1 hi' with h1 | h1
    · exact Or.inr (Subtype.ext (show (s i : ℝ) = 1 by linarith [(s i).2.2]))
    · exact Or.inl (Subtype.ext (show (s i : ℝ) = 0 by linarith [(s i).2.1]))
  have hbd' : ∀ s ∈ Cube.boundary (Fin k), ‖e s‖ = 1 := by
    rintro s ⟨i, hi⟩
    refine le_antisymm (heb s) ((le_norm_iff_abs zero_lt_one).2 ⟨i, ?_⟩)
    show 1 ≤ |2 * (s i : ℝ) - 1|
    rcases hi with hi | hi
    · have h1 : (s i : ℝ) = 0 := congrArg Subtype.val hi
      rw [h1]
      norm_num
    · have h1 : (s i : ℝ) = 1 := congrArg Subtype.val hi
      rw [h1]
      norm_num
  -- the loop
  have h1 : ‖(fun _ => 1 : Fin k → ℝ)‖ = 1 := by rw [pi_norm_const, norm_one]
  have hγ : Continuous fun s => f (wrap (e s)) := hf.comp_continuous (continuous_wrap.comp he)
    fun s => mem_sphere_zero_iff_norm.2 (norm_wrap (e s))
  let γ : GenLoop (Fin k) X (f (wrap fun _ => 1)) :=
    ⟨⟨fun s => f (wrap (e s)), hγ⟩, fun s hs => congrArg f (wrap_eq_of_norm (hbd' s hs) h1)⟩
  haveI := h (f (wrap fun _ => 1))
  have hnull : GenLoop.Homotopic γ GenLoop.const := by
    have h2 : (Quotient.mk (GenLoop.Homotopic.setoid (Fin k) (f (wrap fun _ => 1))) γ :
        HomotopyGroup.Pi k X (f (wrap fun _ => 1))) =
        Quotient.mk (GenLoop.Homotopic.setoid (Fin k) (f (wrap fun _ => 1))) GenLoop.const :=
      Subsingleton.elim _ _
    exact Quotient.exact h2
  obtain ⟨H⟩ := hnull
  have H0 : ∀ s, H (0, s) = f (wrap (e s)) := fun s => H.apply_zero s
  have H1 : ∀ s, H (1, s) = f (wrap fun _ => 1) := fun s => H.apply_one s
  have Hb : ∀ t, ∀ s ∈ Cube.boundary (Fin k), H (t, s) = f (wrap fun _ => 1) := fun t s hs =>
    (H.eq_fst t hs).trans (congrArg f (wrap_eq_of_norm (hbd' s hs) h1))
  -- the cube is a quotient of the domain of the homotopy
  have hΦb : ∀ q : I × (Fin k → I), (1 - (q.1 : ℝ)) • wrap (e q.2) ∈
      closedBall (0 : Option (Fin k) → ℝ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, norm_smul, norm_wrap, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
    linarith [q.1.2.1]
  let Φ : I × (Fin k → I) → closedBall (0 : Option (Fin k) → ℝ) 1 := fun q => ⟨_, hΦb q⟩
  have hΦ : Continuous Φ := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_wrap.comp (he.comp continuous_snd))).subtype_mk _
  have hΦs : Function.Surjective Φ := by
    rintro ⟨v, hv⟩
    have hv1 := mem_closedBall_zero_iff.1 hv
    by_cases hv0 : v = 0
    · refine ⟨(1, fun _ => 0), Subtype.ext ?_⟩
      show (1 - (1 : ℝ)) • wrap (e fun _ => 0) = v
      rw [sub_self, zero_smul, hv0]
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hn.ne'
      obtain ⟨z, hz, hzu⟩ := exists_wrap_eq hk hu
      obtain ⟨s, hs⟩ := hsurj z hz
      refine ⟨(⟨1 - ‖v‖, sub_nonneg.2 hv1, by linarith⟩, s), Subtype.ext ?_⟩
      show (1 - (1 - ‖v‖)) • wrap (e s) = v
      rw [hs, hzu, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hΦq : IsQuotientMap Φ := hΦ.isClosedMap.isQuotientMap hΦ hΦs
  have hfib : ∀ q q', Φ q = Φ q' → H q = H q' := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ hqq
    have h2 : (1 - (t : ℝ)) • wrap (e s) = (1 - (t' : ℝ)) • wrap (e s') := congrArg Subtype.val hqq
    have h3 : 1 - (t : ℝ) = 1 - (t' : ℝ) := by
      have h4 := congrArg norm h2
      rwa [norm_smul, norm_smul, norm_wrap, norm_wrap, mul_one, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 t.2.2), Real.norm_of_nonneg (sub_nonneg.2 t'.2.2)] at h4
    have h5 : t = t' := Subtype.ext (by linarith)
    rw [← h5] at h2 ⊢
    by_cases ht : (1 - (t : ℝ)) = 0
    · have h6 : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
      rw [h6]
      exact (H1 s).trans (H1 s').symm
    · rcases eq_or_norm_of_wrap_eq (heb s) (heb s')
        (smul_right_injective (Option (Fin k) → ℝ) ht h2) with h6 | ⟨h6, h7⟩
      · rw [hinj s s' h6]
      · exact (Hb t s (hbd s h6)).trans (Hb t s' (hbd s' h7)).symm
  obtain ⟨τ, hτ'⟩ := hΦs.hasRightInverse
  have hτ : ∀ v, Φ (τ v) = v := hτ'
  have hg : Continuous fun v => H (τ v) := by
    refine hΦq.continuous_iff.2 ?_
    have h2 : (fun v => H (τ v)) ∘ Φ = H := funext fun q => hfib _ _ (hτ (Φ q))
    rw [h2]
    exact H.continuous
  refine ⟨fun v => if hv : v ∈ closedBall (0 : Option (Fin k) → ℝ) 1 then H (τ ⟨v, hv⟩)
    else f v, ?_, fun v hv => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine hg.congr fun v => ?_
    exact (dif_pos v.2).symm
  · obtain ⟨z, hz, hzv⟩ := exists_wrap_eq hk (mem_sphere_zero_iff_norm.1 hv)
    obtain ⟨s, hs⟩ := hsurj z hz
    have h2 : Φ (0, s) = ⟨v, sphere_subset_closedBall hv⟩ := by
      refine Subtype.ext ?_
      show (1 - (0 : ℝ)) • wrap (e s) = v
      rw [hs, hzv, sub_zero, one_smul]
    refine (dif_pos (sphere_subset_closedBall hv)).trans ?_
    rw [← h2, hfib _ _ (hτ (Φ (0, s))), H0 s, hs, hzv]

/-- Renaming the coordinates does not change the maximum norm. -/
theorem norm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (ε : ι ≃ κ) (z : ι → ℝ) :
    ‖z ∘ ε.symm‖ = ‖z‖ := by
  refine le_antisymm ?_ ?_
  · exact (norm_le_iff_abs (norm_nonneg z)).2 fun i =>
      (norm_le_iff_abs (norm_nonneg z)).1 le_rfl (ε.symm i)
  · refine (norm_le_iff_abs (norm_nonneg _)).2 fun i => ?_
    have h := (norm_le_iff_abs (norm_nonneg (z ∘ ε.symm))).1 le_rfl (ε i)
    have h1 : (z ∘ ε.symm) (ε i) = z i := congrArg z (ε.symm_apply_apply i)
    rwa [h1] at h

/-- **A path connected space with trivial homotopy groups is weakly contractible.** -/
theorem weaklyContractible_of_homotopyGroup {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ (k : ℕ) (x : X), Subsingleton (HomotopyGroup.Pi k X x)) :
    WeaklyContractible (univ : Set X) := by
  refine ⟨univ_nonempty, fun ι _ f hf hfs => ?_⟩
  rcases le_or_gt (Fintype.card ι) 1 with hι | hι
  · exact IsPathConnected.exists_extension isPathConnected_univ hι f hfs
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have hcard : Fintype.card ι = Fintype.card (Option (Fin k)) := by
    rw [Fintype.card_option, Fintype.card_fin, hk]
  let ε : ι ≃ Option (Fin k) := Fintype.equivOfCardEq hcard
  have hc1 : Continuous fun z : Option (Fin k) → ℝ => z ∘ ε :=
    continuous_pi fun i => continuous_apply (ε i)
  have hc2 : Continuous fun z : ι → ℝ => z ∘ ε.symm :=
    continuous_pi fun i => continuous_apply (ε.symm i)
  have hs1 : MapsTo (fun z : Option (Fin k) → ℝ => z ∘ ε) (sphere 0 1) (sphere 0 1) := by
    intro z hz
    refine mem_sphere_zero_iff_norm.2 ?_
    exact (norm_comp_equiv ε.symm z).trans (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨g, hg, hgf⟩ := exists_extension_of_homotopyGroup (k := k) (by omega) (h k)
    (fun z => f (z ∘ ε)) (hf.comp hc1.continuousOn hs1)
  refine ⟨fun z => g (z ∘ ε.symm), hg.comp hc2.continuousOn fun z hz => ?_, fun _ _ => mem_univ _,
    fun z hz => ?_⟩
  · refine mem_closedBall_zero_iff.2 ?_
    rw [norm_comp_equiv]
    exact mem_closedBall_zero_iff.1 hz
  · have h1 : z ∘ ε.symm ∈ sphere (0 : Option (Fin k) → ℝ) 1 := by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [norm_comp_equiv]
      exact mem_sphere_zero_iff_norm.1 hz
    refine (hgf h1).trans (congrArg f ?_)
    funext i
    exact congrArg z (ε.symm_apply_apply i)

/-- The same for a subset. -/
theorem weaklyContractible_of_homotopyGroup_subtype {X : Type*} [TopologicalSpace X] {s : Set X}
    [PathConnectedSpace s] (h : ∀ (k : ℕ) (x : s), Subsingleton (HomotopyGroup.Pi k s x)) :
    WeaklyContractible s := by
  have h1 := (weaklyContractible_of_homotopyGroup h).image
    (IsInducing.subtypeVal : IsInducing (Subtype.val : s → X))
  rwa [image_univ, Subtype.range_coe] at h1

end GroupApproximation.Aspherical
