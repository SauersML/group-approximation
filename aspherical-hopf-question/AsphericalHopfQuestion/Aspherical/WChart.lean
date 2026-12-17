/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CornerChart
public import AsphericalHopfQuestion.Aspherical.Height

/-!
# Charts of `W`

Let `x₀` be a point of `W`, and `C` the set of all `y` with `‖om y x₀‖ = 1/4`. It is a clique, and not empty; let `y₀` be in
`C`. Near `x₀` a point `x` of `W` is given by

* the complex numbers `om w x / ‖om y₀ x‖`, for the other `w` in `C`, and
* the function `flat C (1/2) x`: `x` with the pairs of `C` moved to the middle.

The number `‖om y₀ x‖` can be computed from these data (`mrad`), because the smallest `‖om y x‖` is `1/4`. The direction of
`om y₀ x` can be computed too, because the map to the circle has the value `1` at `x`. So `W` looks like a product of `ℂ`'s
with the part `‖b‖ ≤ 1` of the space `Core C` of all possible `b = flat C (1/2) x` (`exists_chart_W`). No angle is chosen.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

/-! ## The radius -/

section Rad

variable {τ : Type*} [Fintype τ]

/-- The number `r ≥ 1/4` for which the smallest of `r` and the `r ‖ζ w‖` is `1/4`. -/
def mrad (ζ : τ → ℂ) : ℝ := max 1 ‖fun w => ‖ζ w‖⁻¹‖ / 4

theorem inv_le_rad (ζ : τ → ℂ) (w : τ) : ‖ζ w‖⁻¹ ≤ max 1 ‖fun w => ‖ζ w‖⁻¹‖ :=
  (HalfCube.coord_le_norm (x := fun w => ‖ζ w‖⁻¹) (fun w => inv_nonneg.2 (norm_nonneg (ζ w))) w).trans
    (le_max_right _ _)

theorem mrad_ge (ζ : τ → ℂ) : 1 / 4 ≤ mrad ζ := by
  have h : 1 ≤ max 1 ‖fun w => ‖ζ w‖⁻¹‖ := le_max_left _ _
  unfold mrad
  linarith

theorem mrad_pos (ζ : τ → ℂ) : 0 < mrad ζ := lt_of_lt_of_le (by norm_num) (mrad_ge ζ)

theorem mrad_mul_ge {ζ : τ → ℂ} {w : τ} (h : ζ w ≠ 0) : 1 / 4 ≤ mrad ζ * ‖ζ w‖ := by
  have h1 : 0 < ‖ζ w‖ := norm_pos_iff.2 h
  have h2 := mul_le_mul_of_nonneg_right (inv_le_rad ζ w) h1.le
  rw [inv_mul_cancel₀ h1.ne'] at h2
  unfold mrad
  linarith

theorem mrad_attained {ζ : τ → ℂ} (h : ∀ w, ζ w ≠ 0) : mrad ζ = 1 / 4 ∨ ∃ w, mrad ζ * ‖ζ w‖ = 1 / 4 := by
  rcases le_total ‖fun w => ‖ζ w‖⁻¹‖ 1 with h1 | h1
  · left
    unfold mrad
    rw [max_eq_left h1]
  rcases isEmpty_or_nonempty τ with h2 | h2
  · left
    have h3 : (fun w => ‖ζ w‖⁻¹) = 0 := funext fun w => h2.elim w
    unfold mrad
    rw [h3, norm_zero, max_eq_left zero_le_one]
  · right
    obtain ⟨w, hw⟩ := HalfCube.exists_norm (x := fun w => ‖ζ w‖⁻¹) fun w => inv_nonneg.2 (norm_nonneg (ζ w))
    have hw' : ‖ζ w‖⁻¹ = ‖fun w => ‖ζ w‖⁻¹‖ := hw
    refine ⟨w, ?_⟩
    unfold mrad
    rw [max_eq_right h1, ← hw', div_mul_eq_mul_div, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h w))]

theorem mrad_unique {ζ : τ → ℂ} {ρ : ℝ} (h0 : 1 / 4 ≤ ρ) (h1 : ∀ w, 1 / 4 ≤ ρ * ‖ζ w‖)
    (h2 : ρ = 1 / 4 ∨ ∃ w, ρ * ‖ζ w‖ = 1 / 4) : mrad ζ = ρ := by
  have hpos : ∀ w, 0 < ‖ζ w‖ := by
    intro w
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    have h3 := h1 w
    rw [← h, mul_zero] at h3
    norm_num at h3
  have hinv : ∀ w, ‖ζ w‖⁻¹ * (ρ * ‖ζ w‖) = ρ := fun w => by
    rw [mul_comm ρ, ← mul_assoc, inv_mul_cancel₀ (hpos w).ne', one_mul]
  apply le_antisymm
  · have h3 : max 1 ‖fun w => ‖ζ w‖⁻¹‖ ≤ 4 * ρ := by
      refine max_le (by linarith) ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun w => ?_)
      rw [Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg (ζ w)))]
      have h4 := mul_le_mul_of_nonneg_left (h1 w) (inv_pos.2 (hpos w)).le
      rw [hinv w] at h4
      linarith
    unfold mrad
    linarith
  · rcases h2 with h2 | ⟨w, h2⟩
    · rw [h2]
      exact mrad_ge ζ
    · have h3 := hinv w
      rw [h2] at h3
      have h4 := inv_le_rad ζ w
      unfold mrad
      linarith

theorem mrad_le {ζ : τ → ℂ} (h : ∀ w, 9 / 10 < ‖ζ w‖) : mrad ζ ≤ 5 / 18 := by
  have h3 : max 1 ‖fun w => ‖ζ w‖⁻¹‖ ≤ 10 / 9 := by
    refine max_le (by norm_num) ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun w => ?_)
    have h0 : 0 < ‖ζ w‖ := lt_trans (by norm_num) (h w)
    rw [Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    have h4 := mul_le_mul_of_nonneg_left (h w).le (inv_nonneg.2 h0.le)
    rw [inv_mul_cancel₀ h0.ne'] at h4
    linarith
  unfold mrad
  linarith

theorem continuousOn_rad : ContinuousOn (mrad : (τ → ℂ) → ℝ) {ζ | ∀ w, ζ w ≠ 0} := by
  have h : ContinuousOn (fun ζ : τ → ℂ => fun w => ‖ζ w‖⁻¹) {ζ | ∀ w, ζ w ≠ 0} :=
    continuousOn_pi.2 fun w => (continuous_apply w).norm.continuousOn.inv₀ fun ζ hζ => norm_ne_zero_iff.2 (hζ w)
  have h1 : Continuous fun t : ℝ => max 1 t / 4 := (continuous_const.max continuous_id).div_const 4
  exact h1.comp_continuousOn h.norm

end Rad

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-! ## A point with given pairs -/

/-- A point is given by the complex numbers of the pairs and the other coordinates. -/
theorem ext_om {x x' : S.U → ℝ} (h : ∀ y, S.om y x = S.om y x') (h' : ∀ v, (∀ e, S.ι e ≠ v) → x v = x' v) :
    x = x' := by
  funext v
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · exact (S.coord_om_eq y b x).symm.trans ((congrArg (fun z => coord z b) (h y)).trans (S.coord_om_eq y b x'))
  · exact h' v hv

/-- The point with the complex numbers `z`, and the other coordinates of `x`. -/
def put (z : V → ℂ) (x : S.U → ℝ) : S.U → ℝ := Function.extend S.ι (fun e => coord (z e.1) e.2) x

theorem put_pair (z : V → ℂ) (x : S.U → ℝ) (y : V) (b : Bool) : S.put z x (S.ι (y, b)) = coord (z y) b :=
  S.ι.injective.extend_apply _ _ (y, b)

theorem put_of_ne (z : V → ℂ) (x : S.U → ℝ) {v : S.U} (h : ∀ e, S.ι e ≠ v) : S.put z x v = x v :=
  Function.extend_apply' _ _ _ fun ⟨e, he⟩ => h e he

theorem om_put (z : V → ℂ) (x : S.U → ℝ) (y : V) : S.om y (S.put z x) = z y := by
  apply Complex.ext
  · rw [om_re, put_pair, put_pair, coord_tt, coord_ff]
    ring
  · rw [om_im, put_pair, put_pair, coord_tt, coord_ff]
    ring

theorem continuous_put : Continuous fun p : (V → ℂ) × (S.U → ℝ) => S.put p.1 p.2 := by
  refine continuous_pi fun v => ?_
  rcases S.pair_or v with ⟨y, b, rfl⟩ | hv
  · have e : (fun p : (V → ℂ) × (S.U → ℝ) => S.put p.1 p.2 (S.ι (y, b))) = fun p => coord (p.1 y) b :=
      funext fun p => S.put_pair p.1 p.2 y b
    rw [e]
    exact (coord_continuous b).comp ((continuous_apply y).comp continuous_fst)
  · have e : (fun p : (V → ℂ) × (S.U → ℝ) => S.put p.1 p.2 v) = fun p => p.2 v :=
      funext fun p => S.put_of_ne p.1 p.2 hv
    rw [e]
    exact (continuous_apply v).comp continuous_snd

theorem put_mem_Theta {z : V → ℂ} {x : S.U → ℝ} (hx : x ∈ S.Ball)
    (hz : ∀ y, z y = S.om y x ∨ ‖z y‖ ≤ 1 / 2 ∧ ∀ b, x (S.ι (y, b)) ≠ 0) (h1 : ∀ y, 1 / 4 ≤ ‖z y‖)
    (h2 : ∃ y, ‖z y‖ = 1 / 4) : S.put z x ∈ S.Theta := by
  have key : ∀ v, S.put z x v = x v ∨ (0 < S.put z x v ∧ S.put z x v < 1) ∧ x v ≠ 0 := by
    intro v
    rcases S.pair_or v with ⟨y, b, rfl⟩ | h
    · rcases hz y with h3 | ⟨h3, h4⟩
      · left
        rw [put_pair, h3, coord_om_eq]
      · right
        have h5 : ‖S.om y (S.put z x)‖ ≤ 1 / 2 := by
          rw [om_put]
          exact h3
        exact ⟨S.om_near h5 b, h4 b⟩
    · exact Or.inl (S.put_of_ne z x h)
  obtain ⟨⟨h0, hc⟩, hle⟩ := hx
  have t : ∀ v, x v = 0 → S.put z x v = 0 := fun v hv => by
    rcases key v with e | ⟨_, e⟩
    · rw [e, hv]
    · exact absurd hv e
  refine ⟨⟨⟨fun v => ?_, fun v w hvw hadj => (hc v w hvw hadj).imp (t v) (t w)⟩, fun v => ?_⟩, fun y => ?_, ?_⟩
  · rcases key v with e | ⟨⟨e, _⟩, _⟩
    · rw [e]
      exact h0 v
    · exact e.le
  · rcases key v with e | ⟨⟨_, e⟩, _⟩
    · rw [e]
      exact hle v
    · exact e.le
  · rw [om_put]
    exact h1 y
  · obtain ⟨y, hy⟩ := h2
    refine ⟨y, ?_⟩
    rw [om_put]
    exact hy

/-! ## Moving the pairs of a set to a fixed place -/

open Classical in
/-- `x`, with all coordinates of the pairs of `C` changed to `c`. -/
def flat (C : Finset V) (c : ℝ) (x : S.U → ℝ) : S.U → ℝ := fun v =>
  if ∃ y ∈ C, ∃ b, S.ι (y, b) = v then c else x v

variable (C : Finset V)

theorem flat_pair (c : ℝ) (x : S.U → ℝ) {y : V} (hy : y ∈ C) (b : Bool) : S.flat C c x (S.ι (y, b)) = c :=
  if_pos ⟨y, hy, b, rfl⟩

theorem flat_other (c : ℝ) (x : S.U → ℝ) {v : S.U} (h : ¬ ∃ y ∈ C, ∃ b, S.ι (y, b) = v) : S.flat C c x v = x v :=
  if_neg h

theorem not_pair {y : V} (hy : y ∉ C) (b : Bool) : ¬ ∃ y' ∈ C, ∃ b', S.ι (y', b') = S.ι (y, b) := by
  rintro ⟨y', h1, b', h2⟩
  have h3 : y' = y := congrArg Prod.fst (S.ι.injective h2)
  rw [h3] at h1
  exact hy h1

theorem om_flat (c : ℝ) (x : S.U → ℝ) {y : V} (hy : y ∉ C) : S.om y (S.flat C c x) = S.om y x := by
  apply Complex.ext
  · rw [om_re, om_re, S.flat_other C c x (S.not_pair C hy true), S.flat_other C c x (S.not_pair C hy false)]
  · rw [om_im, om_im, S.flat_other C c x (S.not_pair C hy true), S.flat_other C c x (S.not_pair C hy false)]

theorem continuous_flat (c : ℝ) : Continuous (S.flat C c) := by
  refine continuous_pi fun v => ?_
  by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
  · have e : (fun x : S.U → ℝ => S.flat C c x v) = fun _ => c := funext fun x => if_pos h
    rw [e]
    exact continuous_const
  · have e : (fun x : S.U → ℝ => S.flat C c x v) = fun x => x v := funext fun x => if_neg h
    rw [e]
    exact continuous_apply v

/-- The points with all pairs of `C` in the middle. -/
def Core : Set (S.U → ℝ) := {b | b ∈ CliqueCone S.H ∧ ∀ y ∈ C, ∀ β, b (S.ι (y, β)) = 1 / 2}

theorem stable_core : HalfCube.Stable (S.Core C) where
  nonneg _ hx := hx.1.1
  shrink x hx x' h0 h1 h2 := by
    refine ⟨⟨h0, fun v w hvw ha => (hx.1.2 v w hvw ha).imp (h1 v) (h1 w)⟩, fun y hy β => ?_⟩
    have h3 := hx.2 y hy β
    rw [h2 _ (by rw [h3]; norm_num) (by rw [h3]; norm_num), h3]

variable {C}

theorem flat_mem_core {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) (hC : ∀ y ∈ C, ‖S.om y x‖ ≤ 1 / 2) :
    S.flat C (1 / 2) x ∈ S.Core C := by
  have t : ∀ v, x v = 0 → S.flat C (1 / 2) x v = 0 := by
    intro v hv
    by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
    · obtain ⟨y, hy, b, rfl⟩ := h
      exact absurd hv (S.om_near (hC y hy) b).1.ne'
    · rw [S.flat_other C _ x h, hv]
  refine ⟨⟨fun v => ?_, fun v w hvw ha => (hx.2 v w hvw ha).imp (t v) (t w)⟩, fun y hy β => S.flat_pair C _ x hy β⟩
  by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
  · obtain ⟨y, hy, b, rfl⟩ := h
    rw [S.flat_pair C _ x hy b]
    norm_num
  · rw [S.flat_other C _ x h]
    exact hx.1 v

theorem flat_le_one {x : S.U → ℝ} (hx : ∀ v, x v ≤ 1) (v : S.U) : S.flat C (1 / 2) x v ≤ 1 := by
  by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
  · obtain ⟨y, hy, b, rfl⟩ := h
    rw [S.flat_pair C _ x hy b]
    norm_num
  · rw [S.flat_other C _ x h]
    exact hx v

/-- Moving the pairs of `C` to the middle changes only coordinates in `[1/5, 4/5]`. -/
theorem flat_change {x : S.U → ℝ} (hC : ∀ y ∈ C, ‖S.om y x‖ ≤ 5 / 16) (v : S.U) :
    S.flat C (1 / 2) x v = x v ∨
      (1 / 5 ≤ x v ∧ x v ≤ 4 / 5) ∧ 1 / 5 ≤ S.flat C (1 / 2) x v ∧ S.flat C (1 / 2) x v ≤ 4 / 5 := by
  by_cases h : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
  · obtain ⟨y, hy, b, rfl⟩ := h
    right
    rw [S.flat_pair C _ x hy b]
    exact ⟨S.om_near' (hC y hy) b, by norm_num, by norm_num⟩
  · exact Or.inl (S.flat_other C _ x h)

/-- When a point of the core comes back. -/
theorem flat_eq {b x : S.U → ℝ} (hb : b ∈ S.Core C) (h : ∀ y, y ∉ C → S.om y x = S.om y b)
    (h' : ∀ v, (∀ e, S.ι e ≠ v) → x v = b v) : S.flat C (1 / 2) x = b := by
  funext v
  by_cases hv : ∃ y ∈ C, ∃ β, S.ι (y, β) = v
  · obtain ⟨y, hy, β, rfl⟩ := hv
    rw [S.flat_pair C _ x hy β, hb.2 y hy β]
  · rw [S.flat_other C _ x hv]
    rcases S.pair_or v with ⟨y, β, rfl⟩ | hv'
    · have hy : y ∉ C := fun hy => hv ⟨y, hy, β, rfl⟩
      exact (S.coord_om_eq y β x).symm.trans
        ((congrArg (fun z => coord z β) (h y hy)).trans (S.coord_om_eq y β b))
    · exact h' v hv'

/-! ## The map to the circle without one factor -/

section Phase

variable [Fintype V] [DecidableEq V] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ) (y₀ : V)

/-- The map to the circle without the direction of `om y₀`. -/
def ph (x : S.U → ℝ) : ℂ :=
  (∏ y ∈ Finset.univ.erase y₀, S.om y x / (‖S.om y x‖ : ℂ)) * turn (∑ y, S.nwt y x * γ.zeta l y₀ y)

theorem hAt_eq_ph (x : S.U → ℝ) : S.hAt γ l y₀ x = S.om y₀ x / (‖S.om y₀ x‖ : ℂ) * S.ph γ l y₀ x := by
  rw [hAt_def]
  unfold ph
  rw [← mul_assoc, Finset.mul_prod_erase Finset.univ (fun y => S.om y x / (‖S.om y x‖ : ℂ)) (Finset.mem_univ y₀)]

/-- It depends on `om y₀` only through the norm. -/
theorem ph_congr {x x' : S.U → ℝ} (h : ∀ y, y ≠ y₀ → S.om y x = S.om y x') (h0 : ‖S.om y₀ x‖ = ‖S.om y₀ x'‖) :
    S.ph γ l y₀ x = S.ph γ l y₀ x' := by
  have hn : ∀ y, ‖S.om y x‖ = ‖S.om y x'‖ := fun y => by
    by_cases hy : y = y₀
    · rw [hy]
      exact h0
    · rw [h y hy]
  have hw : ∀ y, S.nwt y x = S.nwt y x' := fun y => by
    unfold nwt wt
    simp only [hn]
  have hp : ∏ y ∈ Finset.univ.erase y₀, S.om y x / (‖S.om y x‖ : ℂ) =
      ∏ y ∈ Finset.univ.erase y₀, S.om y x' / (‖S.om y x'‖ : ℂ) :=
    Finset.prod_congr rfl fun y hy => by rw [h y (Finset.ne_of_mem_erase hy)]
  unfold ph
  rw [hp]
  simp only [hw]

theorem norm_ph {x : S.U → ℝ} (hx : x ∈ S.Theta) : ‖S.ph γ l y₀ x‖ = 1 := by
  unfold ph
  rw [norm_mul, norm_turn, mul_one, norm_prod]
  refine Finset.prod_eq_one fun y _ => ?_
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 (S.om_ne_zero hx y))

theorem continuousOn_ph : ContinuousOn (S.ph γ l y₀) S.Theta := by
  have h1 : ContinuousOn (fun x => ∏ y ∈ Finset.univ.erase y₀, S.om y x / (‖S.om y x‖ : ℂ)) S.Theta := by
    refine continuousOn_finsetProd _ fun y _ => ?_
    refine (S.om_continuous y).continuousOn.div
      (Complex.continuous_ofReal.comp (S.om_continuous y).norm).continuousOn fun x hx => ?_
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (S.om_ne_zero hx y))
  have h2 : ContinuousOn (fun x => ∑ y, S.nwt y x * (γ.zeta l y₀ y : ℝ)) S.Theta :=
    continuousOn_finsetSum _ fun y _ => (S.continuousOn_nwt y).mul continuousOn_const
  exact h1.mul (continuous_turn.comp_continuousOn h2)

/-! ## Turning one pair -/

/-- Multiply `om y₀` by `u`. -/
def spin (u : ℂ) (x : S.U → ℝ) : S.U → ℝ := S.put (fun y => if y = y₀ then u * S.om y x else S.om y x) x

omit [Fintype V] in
theorem om_spin_self (u : ℂ) (x : S.U → ℝ) : S.om y₀ (S.spin y₀ u x) = u * S.om y₀ x := by
  unfold spin
  rw [om_put, if_pos rfl]

omit [Fintype V] in
theorem om_spin_ne (u : ℂ) (x : S.U → ℝ) {y : V} (h : y ≠ y₀) : S.om y (S.spin y₀ u x) = S.om y x := by
  unfold spin
  rw [om_put, if_neg h]

omit [Fintype V] in
theorem spin_of_ne (u : ℂ) (x : S.U → ℝ) {v : S.U} (h : ∀ e, S.ι e ≠ v) :
    S.spin y₀ u x v = x v := by
  unfold spin
  exact S.put_of_ne _ _ h

omit [Fintype V] in
theorem norm_om_spin {u : ℂ} (hu : ‖u‖ = 1) (x : S.U → ℝ) (y : V) : ‖S.om y (S.spin y₀ u x)‖ = ‖S.om y x‖ := by
  by_cases h : y = y₀
  · rw [h, om_spin_self, norm_mul, hu, one_mul]
  · rw [S.om_spin_ne y₀ u x h]

omit [Fintype V] in
theorem spin_mem_Theta {u : ℂ} (hu : ‖u‖ = 1) {x : S.U → ℝ} (hx : x ∈ S.Theta) (h : ‖S.om y₀ x‖ ≤ 1 / 2) :
    S.spin y₀ u x ∈ S.Theta := by
  have hn : ∀ y, ‖(if y = y₀ then u * S.om y x else S.om y x : ℂ)‖ = ‖S.om y x‖ := fun y => by
    split_ifs
    · rw [norm_mul, hu, one_mul]
    · rfl
  refine S.put_mem_Theta hx.1 (fun y => ?_) (fun y => ?_) ?_
  · by_cases hy : y = y₀
    · right
      rw [hn, hy]
      exact ⟨h, fun b => (S.om_near h b).1.ne'⟩
    · exact Or.inl (if_neg hy)
  · rw [hn]
    exact hx.2.1 y
  · obtain ⟨y, hy⟩ := hx.2.2
    refine ⟨y, ?_⟩
    rw [hn]
    exact hy

/-- A point of `Theta` with `om y₀` positive and real is turned into `W`. -/
theorem spin_mem_W {x : S.U → ℝ} (hx : x ∈ S.Theta) (h : ‖S.om y₀ x‖ ≤ 1 / 2)
    (hr : S.om y₀ x = (‖S.om y₀ x‖ : ℂ)) :
    S.spin y₀ (starRingEnd ℂ (S.ph γ l y₀ x)) x ∈ S.W γ l := by
  have hu : ‖starRingEnd ℂ (S.ph γ l y₀ x)‖ = 1 := by
    rw [RCLike.norm_conj]
    exact S.norm_ph γ l y₀ hx
  have h1 := S.spin_mem_Theta y₀ hu hx h
  have h2 := S.norm_om_spin y₀ hu x y₀
  have h3 : (‖S.om y₀ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (S.om_ne_zero hx y₀))
  refine (S.mem_W_iff γ l h1 (h2.le.trans h)).2 ?_
  rw [hAt_eq_ph, h2, om_spin_self,
    S.ph_congr γ l y₀ (x' := x) (fun y hy => S.om_spin_ne y₀ _ x hy) h2]
  have h4 : S.om y₀ x / (‖S.om y₀ x‖ : ℂ) = 1 := by
    rw [hr, Complex.norm_real, norm_norm]
    exact div_self h3
  rw [mul_div_assoc, h4, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_ph γ l y₀ hx,
    one_pow, Complex.ofReal_one]

/-- In `W` the direction of `om y₀` can be computed from the rest. -/
theorem om_of_mem_W {x : S.U → ℝ} (hx : x ∈ S.W γ l) (h : ‖S.om y₀ x‖ ≤ 1 / 2) :
    starRingEnd ℂ (S.ph γ l y₀ x) * (‖S.om y₀ x‖ : ℂ) = S.om y₀ x := by
  have h1 := (S.mem_W_iff γ l hx.1 h).1 hx
  rw [hAt_eq_ph] at h1
  have h3 : (‖S.om y₀ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (S.om_ne_zero hx.1 y₀))
  have h4 : S.ph γ l y₀ x * starRingEnd ℂ (S.ph γ l y₀ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, S.norm_ph γ l y₀ hx.1, one_pow, Complex.ofReal_one]
  have h5 : starRingEnd ℂ (S.ph γ l y₀ x) = S.om y₀ x / (‖S.om y₀ x‖ : ℂ) := by
    calc starRingEnd ℂ (S.ph γ l y₀ x)
        = (S.om y₀ x / (‖S.om y₀ x‖ : ℂ) * S.ph γ l y₀ x) * starRingEnd ℂ (S.ph γ l y₀ x) := by rw [h1, one_mul]
      _ = S.om y₀ x / (‖S.om y₀ x‖ : ℂ) := by rw [mul_assoc, h4, mul_one]
  rw [h5]
  exact div_mul_cancel₀ _ h3

end Phase

/-! ## The inverse of the chart -/

section Chart

variable [DecidableEq V] (C) (y₀ : V)

/-- The complex numbers of the pairs, from the coordinates `ζ`, `b`. -/
def zz (ζ : ↥(C.erase y₀) → ℂ) (b : S.U → ℝ) (y : V) : ℂ :=
  if h : y ∈ C.erase y₀ then (mrad ζ : ℂ) * ζ ⟨y, h⟩ else if y = y₀ then (mrad ζ : ℂ) else S.om y b

theorem zz_mem (ζ : ↥(C.erase y₀) → ℂ) (b : S.U → ℝ) (w : ↥(C.erase y₀)) :
    S.zz C y₀ ζ b w.1 = (mrad ζ : ℂ) * ζ w := dif_pos w.2

theorem zz_self (ζ : ↥(C.erase y₀) → ℂ) (b : S.U → ℝ) : S.zz C y₀ ζ b y₀ = (mrad ζ : ℂ) := by
  unfold zz
  rw [dif_neg (Finset.notMem_erase y₀ C), if_pos rfl]

variable {C y₀} in
theorem zz_not (h₀ : y₀ ∈ C) (ζ : ↥(C.erase y₀) → ℂ) (b : S.U → ℝ) {y : V} (hy : y ∉ C) :
    S.zz C y₀ ζ b y = S.om y b := by
  unfold zz
  rw [dif_neg fun h => hy (Finset.mem_of_mem_erase h), if_neg]
  intro h
  rw [h] at hy
  exact hy h₀

/-- The coordinates for which the inverse is good. -/
def Good : Set ((↥(C.erase y₀) → ℂ) × (S.U → ℝ)) :=
  {q | (∀ w, 9 / 10 < ‖q.1 w‖ ∧ ‖q.1 w‖ < 11 / 10) ∧ ∀ y : {y // y ∉ C}, 1 / 4 < ‖S.om y.1 q.2‖}

theorem isOpen_good [Finite V] : IsOpen (S.Good C y₀) := by
  have e : S.Good C y₀ = (⋂ w, {q | 9 / 10 < ‖q.1 w‖} ∩ {q | ‖q.1 w‖ < 11 / 10}) ∩
      ⋂ y : {y // y ∉ C}, {q | 1 / 4 < ‖S.om y.1 q.2‖} := by
    ext q
    simp only [Good, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have h1 : ∀ w, Continuous fun q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) => ‖q.1 w‖ := fun w =>
    ((continuous_apply w).comp continuous_fst).norm
  rw [e]
  exact (isOpen_iInter_of_finite fun w =>
      (isOpen_lt continuous_const (h1 w)).inter (isOpen_lt (h1 w) continuous_const)).inter
    (isOpen_iInter_of_finite fun y => isOpen_lt continuous_const ((S.om_continuous y.1).comp continuous_snd).norm)

/-- The local model of `W`. -/
def Model : Set ((↥(C.erase y₀) → ℂ) × (S.U → ℝ)) := {q | q.2 ∈ S.Core C ∧ ‖q.2‖ ≤ 1}

/-- The point with positive real `om y₀`. -/
def pt (q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)) : S.U → ℝ := S.put (S.zz C y₀ q.1 q.2) q.2

theorem pt_of_ne (q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)) {v : S.U} (h : ∀ e, S.ι e ≠ v) :
    S.pt C y₀ q v = q.2 v := by
  unfold pt
  exact S.put_of_ne _ _ h

theorem om_pt_self (q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)) : S.om y₀ (S.pt C y₀ q) = (mrad q.1 : ℂ) := by
  unfold pt
  rw [om_put, zz_self]

theorem norm_om_pt_self (q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)) : ‖S.om y₀ (S.pt C y₀ q)‖ = mrad q.1 := by
  rw [om_pt_self, Complex.norm_real, Real.norm_of_nonneg (mrad_pos _).le]

theorem continuousOn_pt : ContinuousOn (S.pt C y₀) (S.Good C y₀) := by
  have h0 : ContinuousOn (fun q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) => (mrad q.1 : ℂ)) (S.Good C y₀) := by
    refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_rad.comp continuous_fst.continuousOn ?_)
    intro q hq w
    exact norm_pos_iff.1 (lt_trans (by norm_num) (hq.1 w).1)
  have h1 : ContinuousOn (fun q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) => S.zz C y₀ q.1 q.2)
      (S.Good C y₀) := by
    refine continuousOn_pi.2 fun y => ?_
    by_cases hy : y ∈ C.erase y₀
    · refine (h0.mul ((continuous_apply (⟨y, hy⟩ : ↥(C.erase y₀))).comp continuous_fst).continuousOn).congr ?_
      intro q _
      exact S.zz_mem C y₀ q.1 q.2 ⟨y, hy⟩
    · by_cases hy' : y = y₀
      · refine h0.congr fun q _ => ?_
        rw [hy']
        exact S.zz_self C y₀ q.1 q.2
      · refine ((S.om_continuous y).comp continuous_snd).continuousOn.congr fun q _ => ?_
        show S.zz C y₀ q.1 q.2 y = S.om y q.2
        unfold zz
        rw [dif_neg hy, if_neg hy']
  have h2 : ContinuousOn ((fun p : (V → ℂ) × (S.U → ℝ) => S.put p.1 p.2) ∘
      fun q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) => (S.zz C y₀ q.1 q.2, q.2)) (S.Good C y₀) :=
    S.continuous_put.comp_continuousOn (h1.prodMk continuous_snd.continuousOn)
  exact h2

variable {C y₀}

theorem pt_mem_Theta (h₀ : y₀ ∈ C) {q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)} (hq : q ∈ S.Model C y₀)
    (hg : q ∈ S.Good C y₀) : S.pt C y₀ q ∈ S.Theta := by
  obtain ⟨hb, hb1⟩ := hq
  obtain ⟨hζ, hy⟩ := hg
  have hle : mrad q.1 ≤ 5 / 18 := mrad_le fun w => (hζ w).1
  have hne : ∀ w, q.1 w ≠ 0 := fun w => norm_pos_iff.1 (lt_trans (by norm_num) (hζ w).1)
  have hn : ∀ w : ↥(C.erase y₀), ‖S.zz C y₀ q.1 q.2 w.1‖ = mrad q.1 * ‖q.1 w‖ := fun w => by
    rw [zz_mem, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mrad_pos _).le]
  have hn0 : ‖S.zz C y₀ q.1 q.2 y₀‖ = mrad q.1 := by
    rw [zz_self, Complex.norm_real, Real.norm_of_nonneg (mrad_pos _).le]
  have h12 : ∀ y ∈ C, ∀ b, q.2 (S.ι (y, b)) ≠ 0 := fun y hyC b => by
    rw [hb.2 y hyC b]
    norm_num
  have hball : q.2 ∈ S.Ball := ⟨hb.1, fun v => (HalfCube.coord_le_norm hb.1.1 v).trans hb1⟩
  refine S.put_mem_Theta hball (fun y => ?_) (fun y => ?_) ?_
  · by_cases h1 : y ∈ C
    · right
      refine ⟨?_, h12 y h1⟩
      by_cases h2 : y = y₀
      · rw [h2, hn0]
        linarith
      · rw [hn ⟨y, Finset.mem_erase.2 ⟨h2, h1⟩⟩]
        have h3 := (hζ ⟨y, Finset.mem_erase.2 ⟨h2, h1⟩⟩).2
        have h4 := mul_le_mul hle h3.le (norm_nonneg _) (by norm_num)
        exact h4.trans (by norm_num)
    · exact Or.inl (S.zz_not h₀ q.1 q.2 h1)
  · by_cases h1 : y ∈ C
    · by_cases h2 : y = y₀
      · rw [h2, hn0]
        exact mrad_ge _
      · rw [hn ⟨y, Finset.mem_erase.2 ⟨h2, h1⟩⟩]
        exact mrad_mul_ge (hne _)
    · rw [S.zz_not h₀ q.1 q.2 h1]
      exact (hy ⟨y, h1⟩).le
  · rcases mrad_attained hne with h1 | ⟨w, h1⟩
    · exact ⟨y₀, hn0.trans h1⟩
    · exact ⟨w.1, (hn w).trans h1⟩

variable [Fintype V] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

variable (C y₀) in
/-- The inverse of the chart. -/
def back (q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)) : S.U → ℝ :=
  S.spin y₀ (starRingEnd ℂ (S.ph γ l y₀ (S.pt C y₀ q))) (S.pt C y₀ q)

variable (C y₀) in
/-- The chart. -/
def forth (x : S.U → ℝ) : (↥(C.erase y₀) → ℂ) × (S.U → ℝ) :=
  (fun w => S.om w.1 x / (‖S.om y₀ x‖ : ℂ), S.flat C (1 / 2) x)

theorem back_of_ne (q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)) {v : S.U} (h : ∀ e, S.ι e ≠ v) :
    S.back C y₀ γ l q v = q.2 v := by
  unfold back
  rw [S.spin_of_ne y₀ _ _ h, S.pt_of_ne C y₀ q h]

theorem continuousOn_back (h₀ : y₀ ∈ C) : ContinuousOn (S.back C y₀ γ l) (S.Model C y₀ ∩ S.Good C y₀) := by
  have h1 : ContinuousOn (S.pt C y₀) (S.Model C y₀ ∩ S.Good C y₀) :=
    (S.continuousOn_pt C y₀).mono Set.inter_subset_right
  have h2 : ContinuousOn (fun q => starRingEnd ℂ (S.ph γ l y₀ (S.pt C y₀ q))) (S.Model C y₀ ∩ S.Good C y₀) :=
    Complex.continuous_conj.comp_continuousOn
      ((S.continuousOn_ph γ l y₀).comp h1 fun q hq => S.pt_mem_Theta h₀ hq.1 hq.2)
  have h3 : ContinuousOn (fun q => fun y => (if y = y₀ then
      starRingEnd ℂ (S.ph γ l y₀ (S.pt C y₀ q)) * S.om y (S.pt C y₀ q) else S.om y (S.pt C y₀ q) : ℂ))
      (S.Model C y₀ ∩ S.Good C y₀) := by
    refine continuousOn_pi.2 fun y => ?_
    by_cases hy : y = y₀
    · simp only [if_pos hy]
      exact h2.mul ((S.om_continuous y).comp_continuousOn h1)
    · simp only [if_neg hy]
      exact (S.om_continuous y).comp_continuousOn h1
  exact S.continuous_put.comp_continuousOn (h3.prodMk h1)

/-- What the inverse does. -/
theorem back_spec (h₀ : y₀ ∈ C) {q : (↥(C.erase y₀) → ℂ) × (S.U → ℝ)} (hq : q ∈ S.Model C y₀)
    (hg : q ∈ S.Good C y₀) : S.back C y₀ γ l q ∈ S.W γ l ∧ S.forth C y₀ (S.back C y₀ γ l q) = q := by
  have hT := S.pt_mem_Theta h₀ hq hg
  have hle : mrad q.1 ≤ 5 / 18 := mrad_le fun w => (hg.1 w).1
  have hself := S.norm_om_pt_self C y₀ q
  have hhalf : ‖S.om y₀ (S.pt C y₀ q)‖ ≤ 1 / 2 := by
    rw [hself]
    linarith
  have hu : ‖starRingEnd ℂ (S.ph γ l y₀ (S.pt C y₀ q))‖ = 1 := by
    rw [RCLike.norm_conj]
    exact S.norm_ph γ l y₀ hT
  have hrad : (mrad q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mrad_pos _).ne'
  refine ⟨S.spin_mem_W γ l y₀ hT hhalf (by rw [hself, om_pt_self]), Prod.ext (funext fun w => ?_) ?_⟩
  · have hw : w.1 ≠ y₀ := Finset.ne_of_mem_erase w.2
    show S.om w.1 (S.spin y₀ _ (S.pt C y₀ q)) / (‖S.om y₀ (S.spin y₀ _ (S.pt C y₀ q))‖ : ℂ) = q.1 w
    rw [S.norm_om_spin y₀ hu, hself, S.om_spin_ne y₀ _ _ hw]
    unfold pt
    rw [om_put, zz_mem, mul_comm]
    exact mul_div_cancel_right₀ _ hrad
  · refine S.flat_eq hq.1 (fun y hy => ?_) fun v hv => ?_
    · have hy' : y ≠ y₀ := fun h => hy (by rw [h]; exact h₀)
      show S.om y (S.spin y₀ _ (S.pt C y₀ q)) = S.om y q.2
      rw [S.om_spin_ne y₀ _ _ hy']
      unfold pt
      rw [om_put, S.zz_not h₀ q.1 q.2 hy]
    · exact S.back_of_ne γ l q hv

/-- Where the chart is good. -/
def Mid (C : Finset V) : Set (S.U → ℝ) :=
  {x | (∀ y : C, ‖S.om y.1 x‖ < 5 / 16) ∧ ∀ y : {y // y ∉ C}, 1 / 4 < ‖S.om y.1 x‖}

omit [DecidableEq V] in
theorem isOpen_mid : IsOpen (S.Mid C) := by
  have e : S.Mid C = (⋂ y : C, {x | ‖S.om y.1 x‖ < 5 / 16}) ∩ ⋂ y : {y // y ∉ C}, {x | 1 / 4 < ‖S.om y.1 x‖} := by
    ext x
    simp only [Mid, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  refine IsOpen.inter (isOpen_iInter_of_finite fun y => ?_) (isOpen_iInter_of_finite fun y => ?_)
  · exact isOpen_lt (S.om_continuous y.1).norm continuous_const
  · exact isOpen_lt continuous_const (S.om_continuous y.1).norm

theorem back_forth (h₀ : y₀ ∈ C) {x : S.U → ℝ} (hx : x ∈ S.W γ l) (hm : x ∈ S.Mid C) :
    S.back C y₀ γ l (S.forth C y₀ x) = x := by
  obtain ⟨hC, hC'⟩ := hm
  have hT := hx.1
  have hρ : 0 < ‖S.om y₀ x‖ := norm_pos_iff.2 (S.om_ne_zero hT y₀)
  have hρ' : (‖S.om y₀ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hhalf : ‖S.om y₀ x‖ ≤ 1 / 2 := (hC ⟨y₀, h₀⟩).le.trans (by norm_num)
  have hζ : ∀ w : ↥(C.erase y₀), ‖S.om y₀ x‖ * ‖(S.forth C y₀ x).1 w‖ = ‖S.om w.1 x‖ := fun w => by
    show ‖S.om y₀ x‖ * ‖S.om w.1 x / (‖S.om y₀ x‖ : ℂ)‖ = ‖S.om w.1 x‖
    rw [norm_div, Complex.norm_real, norm_norm, mul_div_assoc', mul_comm]
    exact mul_div_cancel_right₀ _ hρ.ne'
  have hrad : mrad (S.forth C y₀ x).1 = ‖S.om y₀ x‖ := by
    refine mrad_unique (hT.2.1 y₀) (fun w => ?_) ?_
    · rw [hζ]
      exact hT.2.1 w.1
    · obtain ⟨y, hy⟩ := hT.2.2
      have hyC : y ∈ C := by
        by_contra h
        exact absurd hy (hC' ⟨y, h⟩).ne'
      by_cases h : y = y₀
      · left
        rw [← h]
        exact hy
      · right
        exact ⟨⟨y, Finset.mem_erase.2 ⟨h, hyC⟩⟩, (hζ _).trans hy⟩
  have hom : ∀ y, y ≠ y₀ → S.om y (S.pt C y₀ (S.forth C y₀ x)) = S.om y x := by
    intro y hy
    unfold pt
    rw [om_put]
    by_cases h : y ∈ C
    · rw [S.zz_mem C y₀ _ _ ⟨y, Finset.mem_erase.2 ⟨hy, h⟩⟩, hrad]
      show (‖S.om y₀ x‖ : ℂ) * (S.om y x / (‖S.om y₀ x‖ : ℂ)) = S.om y x
      rw [mul_comm]
      exact div_mul_cancel₀ _ hρ'
    · rw [S.zz_not h₀ _ _ h]
      exact S.om_flat C _ x h
  have hself : S.om y₀ (S.pt C y₀ (S.forth C y₀ x)) = (‖S.om y₀ x‖ : ℂ) := by rw [om_pt_self, hrad]
  have hph : S.ph γ l y₀ (S.pt C y₀ (S.forth C y₀ x)) = S.ph γ l y₀ x := by
    refine S.ph_congr γ l y₀ hom ?_
    rw [norm_om_pt_self, hrad]
  refine S.ext_om (fun y => ?_) fun v hv => ?_
  · unfold back
    by_cases hy : y = y₀
    · rw [hy, om_spin_self, hself, hph]
      exact S.om_of_mem_W γ l y₀ hx hhalf
    · rw [S.om_spin_ne y₀ _ _ hy]
      exact hom y hy
  · exact (S.back_of_ne γ l _ hv).trans (S.flat_other C (1 / 2) x fun ⟨y, _, b, h⟩ => hv _ h)

omit [Fintype V] in
theorem forth_mem {x : S.U → ℝ} (hx : x ∈ S.Theta) (hm : x ∈ S.Mid C) :
    S.forth C y₀ x ∈ S.Model C y₀ := by
  have h1 : S.flat C (1 / 2) x ∈ S.Core C :=
    S.flat_mem_core hx.1.1 fun y hy => (hm.1 ⟨y, hy⟩).le.trans (by norm_num)
  exact ⟨h1, S.norm_le_one ⟨h1.1, S.flat_le_one hx.1.2⟩⟩

theorem continuousOn_forth : ContinuousOn (S.forth C y₀) (S.W γ l) := by
  have h1 : ContinuousOn (fun x => fun w : ↥(C.erase y₀) => S.om w.1 x / (‖S.om y₀ x‖ : ℂ)) (S.W γ l) := by
    refine continuousOn_pi.2 fun w => (S.om_continuous w.1).continuousOn.div
      (Complex.continuous_ofReal.comp (S.om_continuous y₀).norm).continuousOn fun x hx => ?_
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (S.om_ne_zero hx.1 y₀))
  exact h1.prodMk (S.continuous_flat C (1 / 2)).continuousOn

/-- **The chart of `W`.** The set `O` is any neighbourhood of the point. -/
theorem exists_chart_W (x₀ : S.W γ l) {O : Set (S.U → ℝ)} (hO : IsOpen O) (h0 : (x₀ : S.U → ℝ) ∈ O) :
    ∃ (C : Finset V) (y₀ : V) (e : OpenPartialHomeomorph (S.W γ l) (S.Model C y₀)), y₀ ∈ C ∧ G.IsClique (C : Set V) ∧
      x₀ ∈ e.source ∧ ∀ x ∈ e.source, (x : S.U → ℝ) ∈ O ∧ (∀ y ∈ C, ‖S.om y x‖ ≤ 5 / 16) ∧
        (e x).1.2 = S.flat C (1 / 2) x := by
  classical
  have hT := x₀.2.1
  obtain ⟨y₀, hy₀⟩ := hT.2.2
  obtain ⟨C, hC⟩ : ∃ C : Finset V, ∀ y, y ∈ C ↔ ‖S.om y x₀‖ = 1 / 4 :=
    ⟨Finset.univ.filter fun y => ‖S.om y x₀‖ = 1 / 4, fun y => by simp⟩
  have h₀ : y₀ ∈ C := (hC y₀).2 hy₀
  have hm : (x₀ : S.U → ℝ) ∈ S.Mid C := by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · rw [(hC y.1).1 y.2]
      norm_num
    · exact lt_of_le_of_ne (hT.2.1 y.1) fun h => y.2 ((hC y.1).2 h.symm)
  have hgood : S.forth C y₀ x₀ ∈ S.Good C y₀ := by
    refine ⟨fun w => ?_, fun y => ?_⟩
    · have h1 : ‖(S.forth C y₀ x₀).1 w‖ = 1 := by
        show ‖S.om w.1 x₀ / (‖S.om y₀ x₀‖ : ℂ)‖ = 1
        rw [norm_div, Complex.norm_real, norm_norm, hy₀, (hC w.1).1 (Finset.mem_of_mem_erase w.2)]
        norm_num
      rw [h1]
      norm_num
    · show 1 / 4 < ‖S.om y.1 (S.flat C (1 / 2) x₀)‖
      rw [S.om_flat C _ _ y.2]
      exact hm.2 y
  obtain ⟨e, h1, _, h3⟩ := Looks.exists_ofSets (A := S.W γ l) (B := S.Model C y₀) (U := S.Mid C ∩ O)
    (V := S.Good C y₀) (f := S.forth C y₀) (g := S.back C y₀ γ l) (S.isOpen_mid.inter hO) (S.isOpen_good C y₀)
    ((S.continuousOn_forth γ l).mono Set.inter_subset_left) (S.continuousOn_back γ l h₀)
    (fun x hx hU _ => S.forth_mem hx.1 hU.1) (fun q hq hV _ => (S.back_spec γ l h₀ hq hV).1)
    (fun x hx hU _ => S.back_forth γ l h₀ hx hU.1) (fun q hq hV _ => (S.back_spec γ l h₀ hq hV).2)
    x₀ ⟨hm, h0⟩ ⟨S.forth C y₀ x₀, S.forth_mem hT hm⟩ rfl hgood
  refine ⟨C, y₀, e, h₀, fun y hy z hz hyz => ?_, h1, fun x hx => ?_⟩
  · have h4 : ∀ y ∈ C, ‖S.om y x₀‖ ≤ 1 / 2 := fun y hy => by
      rw [(hC y).1 hy]
      norm_num
    exact S.adj_of_near hT (h4 y hy) (h4 z hz) hyz
  · obtain ⟨⟨h4, h5⟩, h6⟩ := h3 x hx
    exact ⟨h5, fun y hy => (h4.1 ⟨y, hy⟩).le, congrArg Prod.snd h6⟩

end Chart

end Sphere

end

end AsphericalHopfQuestion.Aspherical
