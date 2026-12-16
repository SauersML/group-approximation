import GroupApproximation.HopfDegreeOne.Complex
import GroupApproximation.HopfDegreeOne.Loops

/-!
# Discs as squares and discs in the plane

The discs of the complex `PC rel` are squares `(u, t)` of which three sides go to one point.  Here
they are compared with the unit disc of the plane.

* `Triang.polar (u, t)`: the point `(1 - u) * exp (2 π i t)` of the plane.
* `Triang.exists_plane_map`: a map of the square that has the same values for `t = 0` and `t = 1`,
  and is constant for `u = 1`, is a map of the plane after `polar`.
* `Triang.tang (u, t)`: the point `(1 - u) * exp (2 π i t) + u`.  It is `1` on three sides of the
  square.  So a map of the plane gives a disc in the sense of `PC` (`Triang.mkDisc`).
* `Triang.sharp`: the map of the disc that doubles the inner half and takes the outer half to the
  circle.
* `PC.homotopic_of_discs`: two maps from `PC rel` are homotopic if they agree on the loops and their
  discs are homotopic with fixed boundary of the square.
-/


namespace GroupApproximation.HopfDegreeOne

open Topology
open scoped unitInterval Real

noncomputable section

namespace Triang

/-! ## Polar coordinates -/

/-- Once around the unit circle of the plane. -/
def circ (t : I) : ℂ := Complex.exp (((2 * π * (t : ℝ) : ℝ) : ℂ) * Complex.I)

theorem circ_eq (t : I) : circ t = (around t : ℂ) := (Circle.coe_exp _).symm

theorem continuous_circ : Continuous circ := by
  unfold circ
  fun_prop

theorem norm_circ (t : I) : ‖circ t‖ = 1 := by
  rw [circ_eq]
  exact Circle.norm_coe _

theorem circ_zero : circ 0 = 1 := by
  rw [circ_eq, around.source, Circle.coe_one]

theorem circ_one : circ 1 = 1 := by
  rw [circ_eq, around.target, Circle.coe_one]

/-- Polar coordinates: `u` is the distance to the circle. -/
def polar (p : I × I) : ℂ := ((1 - (p.1 : ℝ) : ℝ) : ℂ) * circ p.2

theorem continuous_polar : Continuous polar := by
  have h1 : Continuous fun p : I × I ↦ ((1 - (p.1 : ℝ) : ℝ) : ℂ) := by fun_prop
  exact h1.mul (continuous_circ.comp continuous_snd)

theorem norm_polar (p : I × I) : ‖polar p‖ = 1 - p.1 := by
  unfold polar
  rw [norm_mul, norm_circ, mul_one, Complex.norm_real]
  exact Real.norm_of_nonneg (by linarith [p.1.2.2])

theorem polar_zero_left (t : I) : polar (0, t) = circ t := by
  change ((1 - (0 : ℝ) : ℝ) : ℂ) * circ t = circ t
  rw [sub_zero, Complex.ofReal_one, one_mul]

theorem polar_one_left (t : I) : polar (1, t) = 0 := by
  change ((1 - (1 : ℝ) : ℝ) : ℂ) * circ t = 0
  rw [sub_self, Complex.ofReal_zero, zero_mul]

theorem polar_symm_zero (x : I) : polar (σ x, 0) = ((x : ℝ) : ℂ) := by
  change ((1 - (1 - (x : ℝ)) : ℝ) : ℂ) * circ 0 = _
  rw [circ_zero, mul_one, sub_sub_cancel]

theorem exists_polar {z : ℂ} (h : ‖z‖ ≤ 1) : ∃ p, polar p = z := by
  obtain ⟨t, ht⟩ := around_surjective (Circle.exp (Complex.arg z))
  refine ⟨(⟨1 - ‖z‖, by linarith, by linarith [norm_nonneg z]⟩, t), ?_⟩
  change ((1 - (1 - ‖z‖) : ℝ) : ℂ) * circ t = z
  rw [circ_eq, ht, Circle.coe_exp, sub_sub_cancel]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The point of the unit disc that is nearest to a point of the plane. -/
def shrinkToDisc (z : ℂ) : ℂ := z / ((max 1 ‖z‖ : ℝ) : ℂ)

theorem continuous_shrinkToDisc : Continuous shrinkToDisc := by
  have h1 : Continuous fun z : ℂ ↦ ((max 1 ‖z‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  exact continuous_id.div h1 fun z ↦
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

theorem norm_shrinkToDisc (z : ℂ) : ‖shrinkToDisc z‖ ≤ 1 := by
  have h : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  unfold shrinkToDisc
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.le, div_le_one h]
  exact le_max_right _ _

theorem shrinkToDisc_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : shrinkToDisc z = z := by
  unfold shrinkToDisc
  rw [max_eq_left h, Complex.ofReal_one, div_one]

/-- A map of the square that has the same values for `t = 0` and `t = 1`, and is constant for
`u = 1`, is a map of the plane in polar coordinates. -/
theorem exists_plane_map {Z : Type*} [TopologicalSpace Z] (f : C(I × I, Z))
    (h1 : ∀ u, f (u, 0) = f (u, 1)) (h2 : ∀ t, f (1, t) = f (1, 0)) :
    ∃ g : C(ℂ, Z), ∀ p, g (polar p) = f p := by
  let q : C(I × I, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun p ↦ ⟨polar p, mem_closedBall_zero_iff.2 ((norm_polar p).le.trans (by
      linarith [p.1.2.1]))⟩, continuous_polar.subtype_mk _⟩
  have hs : Function.Surjective q := by
    rintro ⟨z, hz⟩
    obtain ⟨p, hp⟩ := exists_polar (mem_closedBall_zero_iff.1 hz)
    exact ⟨p, Subtype.ext hp⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hs
  have hf : Function.FactorsThrough f q := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ h
    have h3 : polar (u, t) = polar (u', t') := congrArg Subtype.val h
    have h4 : u = u' := by
      have h5 : 1 - (u : ℝ) = 1 - (u' : ℝ) :=
        (norm_polar (u, t)).symm.trans ((congrArg norm h3).trans (norm_polar (u', t')))
      exact Subtype.ext (by linarith)
    subst h4
    by_cases h5 : (u : ℝ) = 1
    · have h6 : u = 1 := Subtype.ext h5
      rw [h6]
      exact (h2 t).trans (h2 t').symm
    · have h6 : ((1 - (u : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm h5))
      have h7 : circ t = circ t' := mul_left_cancel₀ h6 h3
      rw [circ_eq, circ_eq] at h7
      exact factorsThrough_around (g := fun t ↦ f (u, t)) (h1 u) (Circle.ext h7)
  let r : C(ℂ, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun z ↦ ⟨shrinkToDisc z, mem_closedBall_zero_iff.2 (norm_shrinkToDisc z)⟩,
      continuous_shrinkToDisc.subtype_mk _⟩
  refine ⟨(hq.lift f hf).comp r, fun p ↦ ?_⟩
  have h3 : r (polar p) = q p := Subtype.ext (shrinkToDisc_of_le (by
    rw [norm_polar]
    linarith [p.1.2.1]))
  change hq.lift f hf (r (polar p)) = f p
  rw [h3]
  exact DFunLike.congr_fun (hq.lift_comp f hf) p

/-! ## Three sides at one point -/

/-- The circles of `polar`, moved so that all of them pass through `1`. -/
def tang (p : I × I) : ℂ := polar p + ((p.1 : ℝ) : ℂ)

theorem continuous_tang : Continuous tang :=
  continuous_polar.add (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))

theorem norm_tang (p : I × I) : ‖tang p‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_polar, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
  linarith

theorem tang_zero_left (t : I) : tang (0, t) = circ t := by
  change polar (0, t) + ((0 : ℝ) : ℂ) = circ t
  rw [polar_zero_left, Complex.ofReal_zero, add_zero]

theorem tang_one_left (t : I) : tang (1, t) = 1 := by
  change polar (1, t) + ((1 : ℝ) : ℂ) = 1
  rw [polar_one_left, Complex.ofReal_one, zero_add]

theorem tang_zero_right (u : I) : tang (u, 0) = 1 := by
  change ((1 - (u : ℝ) : ℝ) : ℂ) * circ 0 + ((u : ℝ) : ℂ) = 1
  rw [circ_zero, mul_one, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]

theorem tang_one_right (u : I) : tang (u, 1) = 1 := by
  change ((1 - (u : ℝ) : ℝ) : ℂ) * circ 1 + ((u : ℝ) : ℂ) = 1
  rw [circ_one, mul_one, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]

/-! ## The inner half -/

/-- The inner half of the disc is doubled, the outer half goes to the circle. -/
def sharp (z : ℂ) : ℂ := z / ((max (1 / 2) ‖z‖ : ℝ) : ℂ)

theorem continuous_sharp : Continuous sharp := by
  have h1 : Continuous fun z : ℂ ↦ ((max (1 / 2) ‖z‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  exact continuous_id.div h1 fun z ↦
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_half_pos (le_max_left _ _)).ne'

/-- The outer half. -/
theorem sharp_polar_of_le {w : I} (h : (w : ℝ) ≤ 1 / 2) (t : I) :
    sharp (polar (w, t)) = circ t := by
  have h0 : ((1 - (w : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by
    intro h2
    linarith)
  unfold sharp
  rw [norm_polar, max_eq_right (by change 1 / 2 ≤ 1 - (w : ℝ); linarith)]
  change ((1 - (w : ℝ) : ℝ) : ℂ) * circ t / ((1 - (w : ℝ) : ℝ) : ℂ) = circ t
  exact mul_div_cancel_left₀ _ h0

/-- The inner half. -/
theorem sharp_polar_of_ge {w v : I} (h : (w : ℝ) = (1 + v) / 2) (t : I) :
    sharp (polar (w, t)) = polar (v, t) := by
  have h0 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by norm_num)
  unfold sharp
  rw [norm_polar, max_eq_left (by change 1 - (w : ℝ) ≤ 1 / 2; linarith [v.2.1]), div_eq_iff h0]
  change ((1 - (w : ℝ) : ℝ) : ℂ) * circ t = ((1 - (v : ℝ) : ℝ) : ℂ) * circ t * ((1 / 2 : ℝ) : ℂ)
  have e : 1 - (w : ℝ) = (1 - (v : ℝ)) * (1 / 2) := by
    rw [h]
    ring
  rw [e, Complex.ofReal_mul]
  ring

theorem sharp_one : sharp 1 = 1 := by
  have h := sharp_polar_of_le (w := 0) (by change (0 : ℝ) ≤ 1 / 2; norm_num) 0
  rwa [polar_zero_left, circ_zero] at h

theorem sharp_circ (t : I) : sharp (circ t) = circ t := by
  have h := sharp_polar_of_le (w := 0) (by change (0 : ℝ) ≤ 1 / 2; norm_num) t
  rwa [polar_zero_left] at h

/-! ## Discs of `PC` from maps of the square -/

section Disc

variable {S R Y : Type*} [TopologicalSpace Y]

/-- A map of the square that is a word on one side and constant on the other three. -/
def mkDisc {y : Y} {g : S → Path y y} {w : List (S × Bool)} (f : C(I × I, Y))
    (h0 : ∀ t, f (0, t) = wordPath g w t) (h1 : ∀ t, f (1, t) = y) (hl : ∀ u, f (u, 0) = y)
    (hr : ∀ u, f (u, 1) = y) : Path (wordPath g w) (Path.refl y) where
  toFun u :=
    { toFun := fun t ↦ f (u, t)
      continuous_toFun := f.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hl u
      target' := hr u }
  continuous_toFun := Path.continuous_uncurry_iff.mp f.continuous
  source' := Path.ext (funext h0)
  target' := Path.ext (funext h1)

theorem mkDisc_apply {y : Y} {g : S → Path y y} {w : List (S × Bool)} (f : C(I × I, Y))
    (h0 : ∀ t, f (0, t) = wordPath g w t) (h1 : ∀ t, f (1, t) = y) (hl : ∀ u, f (u, 0) = y)
    (hr : ∀ u, f (u, 1) = y) (u t : I) : mkDisc f h0 h1 hl hr u t = f (u, t) := rfl

end Disc

end Triang

/-- Two maps from the complex of a presentation are homotopic if they agree on the loops and, for
every relator, their discs are homotopic with fixed boundary of the square. -/
theorem PC.homotopic_of_discs {S R Y : Type*} [TopologicalSpace Y] {rel : R → List (S × Bool)}
    {F F' : C(PC rel, Y)} (hpt : F (PC.pt rel) = F' (PC.pt rel))
    (hloop : ∀ s t, F (PC.loop rel s t) = F' (PC.loop rel s t))
    (h : ∀ r, ∃ H : C((I × I) × I, Y), (∀ p, H (p, 0) = F (PC.disc rel r p.1 p.2)) ∧
      (∀ p, H (p, 1) = F' (PC.disc rel r p.1 p.2)) ∧ ∀ (u t v : I),
        (u = 0 ∨ u = 1 ∨ t = 0 ∨ t = 1) → H ((u, t), v) = F (PC.disc rel r u t)) :
    F.Homotopic F' := by
  choose H h0 h1 hb using h
  let c : C(PC rel, C(I, Y)) :=
    ⟨fun x ↦ ContinuousMap.const I (F x), ContinuousMap.continuous_const'.comp F.continuous⟩
  let g : S → Path (c (PC.pt rel)) (c (PC.pt rel)) := fun s ↦ (PC.loop rel s).map c.continuous
  have hg : ∀ (w : List (S × Bool)) (t : I), c (wordPath (PC.loop rel) w t) = wordPath g w t :=
    fun w t ↦ wordPath_map (f := c) rfl (fun _ _ ↦ rfl) w t
  let D : ∀ r, Path (wordPath g (rel r)) (Path.refl (c (PC.pt rel))) := fun r ↦
    Triang.mkDisc (H r).curry
      (fun t ↦ by
        rw [← hg]
        refine ContinuousMap.ext fun v ↦ ?_
        change H r ((0, t), v) = F (wordPath (PC.loop rel) (rel r) t)
        rw [hb r 0 t v (Or.inl rfl), (PC.disc rel r).source])
      (fun t ↦ ContinuousMap.ext fun v ↦ by
        change H r ((1, t), v) = F (PC.pt rel)
        rw [hb r 1 t v (Or.inr (Or.inl rfl)), (PC.disc rel r).target]
        rfl)
      (fun u ↦ ContinuousMap.ext fun v ↦ by
        change H r ((u, 0), v) = F (PC.pt rel)
        rw [hb r u 0 v (Or.inr (Or.inr (Or.inl rfl))), (PC.disc rel r u).source])
      (fun u ↦ ContinuousMap.ext fun v ↦ by
        change H r ((u, 1), v) = F (PC.pt rel)
        rw [hb r u 1 v (Or.inr (Or.inr (Or.inr rfl))), (PC.disc rel r u).target])
  let Φ : C(PC rel, C(I, Y)) := PC.out g D
  have e0 : ∀ x, Φ x 0 = F x := PC.induction (motive := fun x ↦ Φ x 0 = F x) rfl
    (fun _ _ ↦ rfl) (fun r u t ↦ h0 r (u, t))
  have e1 : ∀ x, Φ x 1 = F' x := PC.induction (motive := fun x ↦ Φ x 1 = F' x) hpt
    hloop (fun r u t ↦ h1 r (u, t))
  exact ⟨{ toFun := fun p ↦ Φ p.2 p.1
           continuous_toFun := (Φ.continuous.comp continuous_snd).eval continuous_fst
           map_zero_left := e0
           map_one_left := e1 }⟩

end

end GroupApproximation.HopfDegreeOne
