/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The ring around a circle, from a line in the covering plane

A group `F` acts on a plane `P`, and `a : P → X` is the quotient map followed by an open embedding.
A lift of a circle to `P` is given by a chart `Ψ` of the whole plane that makes the lift the line
`ℝ × 0` and its generator `w` the translation `(t, r) ↦ (t + 1, r)`. If the strip `|r| < ε` meets
its translates only by powers of `w`, then its image in `X` is a ring:

`exists_annulusChart` gives the chart `e` of this image with `e (a x) = exp (r + 2 π i t)` for
`Ψ x = (t, r)`. It is the chart that `exists_turn` in `Twist/Turn.lean` needs, so there is a Dehn
twist about the circle. `turn_in_strip` says what this twist does upstairs:
`(t, r) ↦ (t + θ / 2 π, r)`, if it turns the circle at height `r` by the angle `θ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology

/-- A section of a map over the image of `D`, with values in `D`. -/
theorem exists_section {Q Z : Type*} [Nonempty Q] (D : Set Q) (f : Q → Z) :
    ∃ s : Z → Q, ∀ x ∈ D, s (f x) ∈ D ∧ f (s (f x)) = f x := by
  classical
  refine ⟨fun q => if hq : ∃ x ∈ D, f x = q then hq.choose else Classical.arbitrary Q,
    fun x hx => ?_⟩
  have hq : ∃ y ∈ D, f y = f x := ⟨x, hx, rfl⟩
  have h1 : (if hq : ∃ y ∈ D, f y = f x then hq.choose else Classical.arbitrary Q) = hq.choose :=
    dite_eq_left hq
  change (if hq : ∃ y ∈ D, f y = f x then hq.choose else Classical.arbitrary Q) ∈ D ∧
    f (if hq : ∃ y ∈ D, f y = f x then hq.choose else Classical.arbitrary Q) = f x
  rw [h1]
  exact hq.choose_spec

/-- Two open maps with the same fibres on an open set give a chart. -/
theorem exists_chart_of_fibres {Q X Y : Type*} [TopologicalSpace Q] [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Q] {D : Set Q} (hD : IsOpen D) {a : Q → X} {b : Q → Y}
    (ha : Continuous a) (hao : IsOpenMap a) (hb : Continuous b) (hbo : IsOpenMap b)
    (h : ∀ x ∈ D, ∀ y ∈ D, a x = a y ↔ b x = b y) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = a '' D ∧ e.target = b '' D ∧
      ∀ x ∈ D, e (a x) = b x := by
  obtain ⟨s, hs⟩ := exists_section D a
  obtain ⟨r, hr⟩ := exists_section D b
  have hab : ∀ x ∈ D, b (s (a x)) = b x := fun x hx => (h _ (hs x hx).1 _ hx).1 (hs x hx).2
  have hba : ∀ x ∈ D, a (r (b x)) = a x := fun x hx => (h _ (hr x hx).1 _ hx).2 (hr x hx).2
  have c1 : ContinuousOn (fun q => b (s q)) (a '' D) := by
    rintro _ ⟨x, hx, rfl⟩
    change Filter.Tendsto (fun q => b (s q)) (𝓝[a '' D] (a x)) (𝓝 (b (s (a x))))
    rw [hab x hx]
    intro V hV
    have h1 : a '' (b ⁻¹' V ∩ D) ∈ 𝓝 (a x) :=
      hao.image_mem_nhds (Filter.inter_mem (hb.continuousAt hV) (hD.mem_nhds hx))
    have h2 : a '' (b ⁻¹' V ∩ D) ∈ 𝓝[a '' D] (a x) := mem_nhdsWithin_of_mem_nhds h1
    refine Filter.mem_map.2 (Filter.mem_of_superset h2 ?_)
    rintro _ ⟨y, ⟨hy, hyD⟩, rfl⟩
    change b (s (a y)) ∈ V
    rw [hab y hyD]
    exact hy
  have c2 : ContinuousOn (fun q => a (r q)) (b '' D) := by
    rintro _ ⟨x, hx, rfl⟩
    change Filter.Tendsto (fun q => a (r q)) (𝓝[b '' D] (b x)) (𝓝 (a (r (b x))))
    rw [hba x hx]
    intro V hV
    have h1 : b '' (a ⁻¹' V ∩ D) ∈ 𝓝 (b x) :=
      hbo.image_mem_nhds (Filter.inter_mem (ha.continuousAt hV) (hD.mem_nhds hx))
    have h2 : b '' (a ⁻¹' V ∩ D) ∈ 𝓝[b '' D] (b x) := mem_nhdsWithin_of_mem_nhds h1
    refine Filter.mem_map.2 (Filter.mem_of_superset h2 ?_)
    rintro _ ⟨y, ⟨hy, hyD⟩, rfl⟩
    change a (r (b y)) ∈ V
    rw [hba y hyD]
    exact hy
  let e : OpenPartialHomeomorph X Y :=
    { toFun := fun q => b (s q)
      invFun := fun q => a (r q)
      source := a '' D
      target := b '' D
      map_source' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hab x hx).symm⟩
      map_target' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hba x hx).symm⟩
      left_inv' := by
        rintro _ ⟨x, hx, rfl⟩
        have h1 : a (r (b (s (a x)))) = a x := by rw [hab x hx, hba x hx]
        exact h1
      right_inv' := by
        rintro _ ⟨x, hx, rfl⟩
        have h1 : b (s (a (r (b x)))) = b x := by rw [hba x hx, hab x hx]
        exact h1
      open_source := hao D hD
      open_target := hbo D hD
      continuousOn_toFun := c1
      continuousOn_invFun := c2 }
  exact ⟨e, rfl, rfl, hab⟩

/-- The covering `(t, r) ↦ exp (r + 2 π i t)` of the plane without `0`. -/
def wrap (u : ℝ × ℝ) : ℂ := Complex.exp ⟨u.2, 2 * Real.pi * u.1⟩

theorem norm_wrap (u : ℝ × ℝ) : ‖wrap u‖ = Real.exp u.2 := Complex.norm_exp _

theorem wrap_eq_iff {u v : ℝ × ℝ} : wrap u = wrap v ↔ ∃ n : ℤ, u = (v.1 + n, v.2) := by
  have h0 : ∀ n : ℤ, (n : ℂ) * (2 * Real.pi * Complex.I) = ⟨0, n * (2 * Real.pi)⟩ := by
    intro n
    apply Complex.ext <;> simp
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    rw [h0] at hn
    have h1 : u.2 = v.2 + 0 := congrArg Complex.re hn
    have h2 : 2 * Real.pi * u.1 = 2 * Real.pi * v.1 + n * (2 * Real.pi) := congrArg Complex.im hn
    refine ⟨n, Prod.ext ?_ (h1.trans (add_zero _))⟩
    change u.1 = v.1 + n
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    rw [h2]
    ring
  · rintro ⟨n, rfl⟩
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    rw [h0]
    refine Complex.ext (add_zero _).symm ?_
    change 2 * Real.pi * (v.1 + n) = 2 * Real.pi * v.1 + n * (2 * Real.pi)
    ring

/-- The exponent of `wrap`, as a homeomorphism of the plane. -/
def wrapExp : ℝ × ℝ ≃ₜ ℂ where
  toFun u := ⟨u.2, 2 * Real.pi * u.1⟩
  invFun z := (z.im / (2 * Real.pi), z.re)
  left_inv u := Prod.ext (mul_div_cancel_left₀ u.1 Real.two_pi_pos.ne') rfl
  right_inv z := Complex.ext rfl (mul_div_cancel₀ z.im Real.two_pi_pos.ne')
  continuous_toFun := by
    have h : (fun u : ℝ × ℝ => (⟨u.2, 2 * Real.pi * u.1⟩ : ℂ)) =
        fun u : ℝ × ℝ => (u.2 : ℂ) + ((2 * Real.pi * u.1 : ℝ) : ℂ) * Complex.I :=
      funext fun u => Complex.mk_eq_add_mul_I _ _
    rw [h]
    exact (Complex.continuous_ofReal.comp continuous_snd).add ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_fst)).mul continuous_const)
  continuous_invFun := (Complex.continuous_im.div_const _).prodMk Complex.continuous_re

theorem continuous_wrap : Continuous wrap := Complex.continuous_exp.comp wrapExp.continuous

theorem isOpenMap_wrap : IsOpenMap wrap := Complex.isOpenMap_exp.comp wrapExp.isOpenMap

theorem wrap_add (t r θ : ℝ) :
    wrap (t + θ / (2 * Real.pi), r) = wrap (t, r) * Complex.exp (θ * Complex.I) := by
  have h : (⟨r, 2 * Real.pi * (t + θ / (2 * Real.pi))⟩ : ℂ) =
      ⟨r, 2 * Real.pi * t⟩ + θ * Complex.I := by
    rw [mul_add, mul_div_cancel₀ θ Real.two_pi_pos.ne']
    apply Complex.ext <;> simp
  change Complex.exp ⟨r, 2 * Real.pi * (t + θ / (2 * Real.pi))⟩ =
    Complex.exp ⟨r, 2 * Real.pi * t⟩ * Complex.exp (θ * Complex.I)
  rw [h, Complex.exp_add]

theorem wrap_log {v : ℂ} (hv : v ≠ 0) : wrap (v.arg / (2 * Real.pi), Real.log ‖v‖) = v := by
  have h : (⟨Real.log ‖v‖, 2 * Real.pi * (v.arg / (2 * Real.pi))⟩ : ℂ) = Complex.log v := by
    refine Complex.ext (Complex.log_re v).symm ?_
    rw [Complex.log_im]
    exact mul_div_cancel₀ v.arg Real.two_pi_pos.ne'
  change Complex.exp ⟨Real.log ‖v‖, 2 * Real.pi * (v.arg / (2 * Real.pi))⟩ = v
  rw [h, Complex.exp_log hv]

section Line

variable {P F X : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group F] [MulAction F P]
  {a : P → X} (Ψ : P ≃ₜ ℝ × ℝ) {w : F}

/-- The powers of `w` are the translations by integers. -/
theorem chart_zpow (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) (n : ℤ) (x : P) :
    Ψ (w ^ n • x) = ((Ψ x).1 + n, (Ψ x).2) := by
  induction n using Int.induction_on generalizing x with
  | zero => rw [zpow_zero, one_smul, Int.cast_zero, add_zero]
  | succ k ih =>
    rw [zpow_add_one, mul_smul, ih, hw]
    refine Prod.ext ?_ rfl
    change (Ψ x).1 + 1 + ((k : ℤ) : ℝ) = (Ψ x).1 + (((k : ℤ) + 1 : ℤ) : ℝ)
    push_cast
    ring
  | pred k ih =>
    have h1 := hw (w⁻¹ • x)
    rw [smul_inv_smul] at h1
    have h2 : (Ψ x).1 = (Ψ (w⁻¹ • x)).1 + 1 := congrArg Prod.fst h1
    have h3' := congrArg Prod.snd h1
    have h3 : (Ψ x).2 = (Ψ (w⁻¹ • x)).2 := h3'
    rw [zpow_sub_one, mul_smul, ih, h2, h3]
    refine Prod.ext ?_ rfl
    change (Ψ (w⁻¹ • x)).1 + ((-(k : ℤ) : ℤ) : ℝ) =
      (Ψ (w⁻¹ • x)).1 + 1 + ((-(k : ℤ) - 1 : ℤ) : ℝ)
    push_cast
    ring

/-- **The ring around a circle, from the strip around its lift.** -/
theorem exists_annulusChart (ha : Continuous a) (hao : IsOpenMap a)
    (hF : ∀ x y : P, a x = a y ↔ x ∈ MulAction.orbit F y)
    (hw : ∀ x, Ψ (w • x) = ((Ψ x).1 + 1, (Ψ x).2)) {ε : ℝ}
    (hd : ∀ (g : F) (x : P), |(Ψ x).2| < ε → |(Ψ (g • x)).2| < ε → g ∈ Subgroup.zpowers w) :
    ∃ e : OpenPartialHomeomorph X ℂ, e.source = a '' {x | |(Ψ x).2| < ε} ∧
      e.target = {v | Real.exp (-ε) < ‖v‖ ∧ ‖v‖ < Real.exp ε} ∧
      ∀ x, |(Ψ x).2| < ε → e (a x) = wrap (Ψ x) := by
  have hP : Nonempty P := ⟨Ψ.symm (0, 0)⟩
  have hD : IsOpen {x | |(Ψ x).2| < ε} :=
    isOpen_lt (continuous_snd.comp Ψ.continuous).abs continuous_const
  obtain ⟨e, h1, h2, h3⟩ := exists_chart_of_fibres hD ha hao (continuous_wrap.comp Ψ.continuous)
    (isOpenMap_wrap.comp Ψ.isOpenMap) (fun x hx y hy => by
      rw [hF]
      change x ∈ MulAction.orbit F y ↔ wrap (Ψ x) = wrap (Ψ y)
      rw [wrap_eq_iff]
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hd g y hy hx)
        exact ⟨n, chart_zpow Ψ hw n y⟩
      · rintro ⟨n, hn⟩
        exact ⟨w ^ n, Ψ.injective ((chart_zpow Ψ hw n y).trans hn.symm)⟩)
  refine ⟨e, h1, h2.trans ?_, fun x hx => h3 x hx⟩
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : |(Ψ x).2| < ε := hx
    change Real.exp (-ε) < ‖wrap (Ψ x)‖ ∧ ‖wrap (Ψ x)‖ < Real.exp ε
    rw [norm_wrap, Real.exp_lt_exp, Real.exp_lt_exp]
    exact abs_lt.1 hx'
  · rintro ⟨hv1, hv2⟩
    have hv0 : 0 < ‖v‖ := (Real.exp_pos _).trans hv1
    refine ⟨Ψ.symm (v.arg / (2 * Real.pi), Real.log ‖v‖), ?_, ?_⟩
    · change |(Ψ (Ψ.symm (v.arg / (2 * Real.pi), Real.log ‖v‖))).2| < ε
      rw [Ψ.apply_symm_apply, abs_lt]
      exact ⟨(Real.lt_log_iff_exp_lt hv0).2 hv1, (Real.log_lt_iff_lt_exp hv0).2 hv2⟩
    · change wrap (Ψ (Ψ.symm (v.arg / (2 * Real.pi), Real.log ‖v‖))) = v
      rw [Ψ.apply_symm_apply, wrap_log (norm_pos_iff.1 hv0)]

omit [Group F] [MulAction F P] in
/-- A turn by the angle `θ` in the chart of the ring is a translation by `θ / 2 π` in the strip. -/
theorem turn_in_strip {e : OpenPartialHomeomorph X ℂ} {ε : ℝ}
    (h1 : e.source = a '' {x | |(Ψ x).2| < ε})
    (h3 : ∀ x, |(Ψ x).2| < ε → e (a x) = wrap (Ψ x)) {x : P} (hx : |(Ψ x).2| < ε) (θ : ℝ) :
    e.symm (e (a x) * Complex.exp (θ * Complex.I)) =
      a (Ψ.symm ((Ψ x).1 + θ / (2 * Real.pi), (Ψ x).2)) := by
  have h4 := Ψ.apply_symm_apply ((Ψ x).1 + θ / (2 * Real.pi), (Ψ x).2)
  have h5 : |(Ψ (Ψ.symm ((Ψ x).1 + θ / (2 * Real.pi), (Ψ x).2))).2| < ε := by
    rw [h4]
    exact hx
  have h6 : e (a x) * Complex.exp (θ * Complex.I) =
      e (a (Ψ.symm ((Ψ x).1 + θ / (2 * Real.pi), (Ψ x).2))) := by
    rw [h3 _ h5, h4, h3 x hx, wrap_add]
  rw [h6]
  refine e.left_inv ?_
  rw [h1]
  exact ⟨_, h5, rfl⟩

end Line

end LochNessFiniteQuotients

end
