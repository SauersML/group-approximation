/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.GaugeAtlas
public import AsphericalHopfQuestion.Aspherical.TorusGroup
public import AsphericalHopfQuestion.Aspherical.TorusWall

/-!
# The atlas of the space of tori

The functions to the group are given by a formula (`gau`).  Take a vertex `y` with positive depth and
a set `τ` of vertices.  On the chart of `(y, τ)` the point of the circle of a vertex in `τ` is not
`1`, and that of any other vertex is not `-1`.  The function is the product of two terms: the element
of the torus that has the exponent `1` at the vertices of `τ` with a point in the lower half of the
circle, and the group element of the edge from `y` to the base vertex.

* `torusAtlas`: these functions form an atlas.
* `isPotential_gau`: a general way to compute transports.
* `isPotential_turn`, `ev_turn`: if the circle of `z` turns once, the transport is the generator of
  `z`, seen from the base vertex.
* `torusT`: the transport with values in the group with the generators in `M`; `torusT_inc`: these
  fit together.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology Filter
open scoped unitInterval

noncomputable section

/-! ## The circle, cut at `-1` -/

section Circle

/-- `1` on the lower half of the circle, otherwise `0`. -/
def lower (u : ℂ) : ℤ := if u.im < 0 then 1 else 0

theorem lower_neg {u : ℂ} (h : u.im < 0) : lower u = 1 := if_pos h

theorem lower_nonneg {u : ℂ} (h : 0 ≤ u.im) : lower u = 0 := if_neg (not_lt.2 h)

theorem lower_minus : lower (-1) = 0 := lower_nonneg (by
  rw [Complex.neg_im, Complex.one_im, neg_zero])

theorem im_ne_zero {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) (h2 : u ≠ -1) : u.im ≠ 0 := by
  intro h
  have h3 := (unit_iff u).1 hu
  rw [h] at h3
  have h4 : (u.re - 1) * (u.re + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h1 (Complex.ext (sub_eq_zero.1 h5) h)
  · refine h2 (Complex.ext ?_ ?_)
    · rw [Complex.neg_re, Complex.one_re]
      linarith
    · rw [h, Complex.neg_im, Complex.one_im, neg_zero]

theorem eventually_lower {u₀ : ℂ} (h : u₀.im ≠ 0) : ∀ᶠ u in 𝓝 u₀, lower u = lower u₀ := by
  have o1 : IsOpen {u : ℂ | u.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have o2 : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [o1.mem_nhds h] with u hu
    rw [lower_neg h]
    exact lower_neg hu
  · filter_upwards [o2.mem_nhds h] with u hu
    rw [lower_nonneg (le_of_lt h)]
    exact lower_nonneg (le_of_lt hu)

/-- The point of the circle at the angle `2 π x`. -/
def circ (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem circ_re (x : ℝ) : (circ x).re = Real.cos (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_re _

theorem circ_im (x : ℝ) : (circ x).im = Real.sin (2 * Real.pi * x) :=
  Complex.exp_ofReal_mul_I_im _

theorem norm_circ (x : ℝ) : ‖circ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_circ : Continuous circ :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul continuous_const)

theorem circ_zero : circ 0 = 1 := by
  rw [circ, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

theorem circ_one : circ 1 = 1 := by
  have h1 : (circ 1).re = 1 := by rw [circ_re, mul_one, Real.cos_two_pi]
  have h2 : (circ 1).im = 0 := by rw [circ_im, mul_one, Real.sin_two_pi]
  exact Complex.ext h1 h2

/-- How often the point at the angle `2 π x` has passed `-1`. -/
def wind (x : ℝ) : ℤ := ⌈x - 1 / 2⌉

theorem wind_add_one (x : ℝ) : wind (x + 1) = wind x + 1 := by
  have e : x + 1 - 1 / 2 = x - 1 / 2 + 1 := by ring
  rw [wind, wind, e, Int.ceil_add_one]

theorem circ_half_int (n : ℤ) : circ (n + 1 / 2) = -1 := by
  have e : 2 * Real.pi * ((n : ℝ) + 1 / 2) = Real.pi + n * (2 * Real.pi) := by ring
  have h1 : (circ (n + 1 / 2)).re = -1 := by
    rw [circ_re, e, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have h2 : (circ (n + 1 / 2)).im = 0 := by
    rw [circ_im, e, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  refine Complex.ext ?_ ?_
  · rw [h1, Complex.neg_re, Complex.one_re]
  · rw [h2, Complex.neg_im, Complex.one_im, neg_zero]

theorem circ_im_near (n : ℤ) (x : ℝ) :
    (circ x).im = -Real.sin (2 * Real.pi * (x - (n + 1 / 2))) := by
  have e : 2 * Real.pi * x =
      2 * Real.pi * (x - ((n : ℝ) + 1 / 2)) + Real.pi + n * (2 * Real.pi) := by ring
  rw [circ_im, e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]

/-- Away from `-1` the count does not change. -/
theorem eventually_wind {x₀ : ℝ} (h : circ x₀ ≠ -1) : ∀ᶠ x in 𝓝 x₀, wind x = wind x₀ := by
  have h1 : (wind x₀ : ℝ) < x₀ - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have h2 : x₀ - 1 / 2 ≤ wind x₀ := Int.le_ceil _
  have h3 : x₀ - 1 / 2 ≠ wind x₀ := by
    intro e
    apply h
    have e' : x₀ = (wind x₀ : ℝ) + 1 / 2 := by linarith
    rw [e']
    exact circ_half_int _
  have h4 : x₀ - 1 / 2 < wind x₀ := lt_of_le_of_ne h2 h3
  filter_upwards [Ioo_mem_nhds (show (wind x₀ : ℝ) - 1 / 2 < x₀ by linarith)
    (show x₀ < (wind x₀ : ℝ) + 1 / 2 by linarith)] with x hx
  exact Int.ceil_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- At `-1` the count changes as the half of the circle does. -/
theorem eventually_wind_lower {x₀ : ℝ} (h : circ x₀ = -1) :
    ∀ᶠ x in 𝓝 x₀, wind x - lower (circ x) = wind x₀ - lower (circ x₀) := by
  have hp : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, x₀ = n + 1 / 2 := by
    have h1 : Real.cos (2 * Real.pi * x₀) = -1 := by
      rw [← circ_re, h, Complex.neg_re, Complex.one_re]
    have h2 : Real.cos (2 * Real.pi * x₀ - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, h1, neg_neg]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h2
    refine ⟨n, mul_left_cancel₀ hp.ne' ?_⟩
    linear_combination -hn
  have key : ∀ x : ℝ, (n : ℝ) < x → x < n + 1 → wind x - lower (circ x) = n := by
    intro x hx1 hx2
    have him := circ_im_near n x
    rcases le_or_gt x (n + 1 / 2) with hx | hx
    · have h1 : 0 ≤ (circ x).im := by
        rw [him, ← Real.sin_neg]
        have a1 := mul_nonneg hp.le (sub_nonneg.2 hx)
        have a2 := mul_nonneg hp.le (sub_nonneg.2 hx1.le)
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have h2 : wind x = n := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [lower_nonneg h1, h2, sub_zero]
    · have h1 : (circ x).im < 0 := by
        rw [him]
        have a2 := mul_pos hp (sub_pos.2 hx2)
        exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hp (sub_pos.2 hx))
          (by linarith))
      have h2 : wind x = n + 1 := by
        refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
        · push_cast
          linarith
        · push_cast
          linarith
      rw [lower_neg h1, h2, add_sub_cancel_right]
  filter_upwards [Ioo_mem_nhds (show (n : ℝ) < x₀ by linarith)
    (show x₀ < (n : ℝ) + 1 by linarith)] with x hx
  rw [key x hx.1 hx.2, key x₀ (by linarith) (by linarith)]

end Circle

/-! ## The charts -/

section Charts

variable {V : Type} {G : SimpleGraph V} {M : Set V}

/-- The chart of a vertex and a set of vertices. -/
def chart (G : SimpleGraph V) (M : Set V) (i : V × Finset V) : Set (XX G M) :=
  {f | 0 < (f.1 i.1).1 ∧ ∀ z, (z ∈ i.2 → (f.1 z).2 ≠ 1) ∧ (z ∉ i.2 → (f.1 z).2 ≠ -1)}

theorem isOpen_chart [Finite V] (i : V × Finset V) : IsOpen (chart G M i) := by
  have h : ∀ z, IsOpen {f : XX G M | (z ∈ i.2 → (f.1 z).2 ≠ 1) ∧ (z ∉ i.2 → (f.1 z).2 ≠ -1)} := by
    intro z
    by_cases hz : z ∈ i.2
    · have e : {f : XX G M | (z ∈ i.2 → (f.1 z).2 ≠ 1) ∧ (z ∉ i.2 → (f.1 z).2 ≠ -1)} =
          (fun f : XX G M ↦ (f.1 z).2) ⁻¹' {1}ᶜ :=
        Set.ext fun f ↦ ⟨fun h ↦ h.1 hz, fun h ↦ ⟨fun _ ↦ h, fun h' ↦ absurd hz h'⟩⟩
      rw [e]
      exact isOpen_compl_singleton.preimage (continuous_at_vertex z)
    · have e : {f : XX G M | (z ∈ i.2 → (f.1 z).2 ≠ 1) ∧ (z ∉ i.2 → (f.1 z).2 ≠ -1)} =
          (fun f : XX G M ↦ (f.1 z).2) ⁻¹' {-1}ᶜ :=
        Set.ext fun f ↦ ⟨fun h ↦ h.2 hz, fun h ↦ ⟨fun h' ↦ absurd h' hz, fun _ ↦ h⟩⟩
      rw [e]
      exact isOpen_compl_singleton.preimage (continuous_at_vertex z)
  have e : chart G M i = {f : XX G M | 0 < (f.1 i.1).1} ∩
      ⋂ z, {f : XX G M | (z ∈ i.2 → (f.1 z).2 ≠ 1) ∧ (z ∉ i.2 → (f.1 z).2 ≠ -1)} :=
    Set.ext fun f ↦ ⟨fun h ↦ ⟨h.1, Set.mem_iInter.2 h.2⟩, fun h ↦ ⟨h.1, Set.mem_iInter.1 h.2⟩⟩
  rw [e]
  exact (isOpen_lt continuous_const (continuous_depth i.1)).inter (isOpen_iInter_of_finite h)

theorem busy_of_chart {i : V × Finset V} {f : XX G M} (h : f ∈ chart G M i) : f.1 i.1 ≠ idle :=
  busy_of_depth h.1.ne'

/-- The vertices with the point `-1`. -/
theorem exists_minus [Finite V] (f : V → ℝ × ℂ) : ∃ τ : Finset V, ∀ z, z ∈ τ ↔ (f z).2 = -1 :=
  ⟨(Set.toFinite {z | (f z).2 = -1}).toFinset, fun _ ↦ Set.Finite.mem_toFinset _⟩

theorem mem_chart {f : XX G M} {y : V} (hy : 0 < (f.1 y).1) {τ : Finset V}
    (hτ : ∀ z, z ∈ τ ↔ (f.1 z).2 = -1) : f ∈ chart G M (y, τ) :=
  ⟨hy, fun z ↦ ⟨fun h h' ↦ neg_one_ne_one (((hτ z).1 h).symm.trans h'), fun h h' ↦ h ((hτ z).2 h')⟩⟩

/-- Every point lies in a chart that uses only vertices of `M`. -/
theorem exists_chart [Finite V] (f : XX G M) :
    ∃ i : V × Finset V, f ∈ chart G M i ∧ ∀ z ∈ i.2, z ∈ M := by
  obtain ⟨y, hy⟩ := f.2.2.2
  obtain ⟨τ, hτ⟩ := exists_minus f.1
  refine ⟨(y, τ), mem_chart (by rw [hy]; exact one_pos) hτ, fun z hz ↦ ?_⟩
  by_contra h
  exact f.2.2.1 z h ((hτ z).1 hz)

open Classical in
/-- The exponents: `1` at the vertices of `τ` with a point in the lower half of the circle. -/
def low (τ : Finset V) (f : V → ℝ × ℂ) (z : V) : ℤ := if z ∈ τ then lower (f z).2 else 0

theorem low_pos {τ : Finset V} {z : V} (h : z ∈ τ) (f : V → ℝ × ℂ) :
    low τ f z = lower (f z).2 := if_pos h

theorem low_neg {τ : Finset V} {z : V} (h : z ∉ τ) (f : V → ℝ × ℂ) : low τ f z = 0 := if_neg h

theorem busy_of_low {i : V × Finset V} {f : XX G M} (h : f ∈ chart G M i) (z : V)
    (hz : low i.2 f.1 z ≠ 0) : f.1 z ≠ idle := by
  intro e
  by_cases hi : z ∈ i.2
  · exact (h.2 z).1 hi (by rw [e]; rfl)
  · exact hz (low_neg hi _)

/-- Where two charts meet, the difference of the exponents is locally constant. -/
theorem eventually_low [Finite V] {i j : V × Finset V} {f₀ : XX G M} (hi : f₀ ∈ chart G M i)
    (hj : f₀ ∈ chart G M j) :
    ∀ᶠ f : XX G M in 𝓝 f₀, low i.2 f.1 - low j.2 f.1 = low i.2 f₀.1 - low j.2 f₀.1 := by
  have h : ∀ z, ∀ᶠ f : XX G M in 𝓝 f₀,
      (low i.2 f.1 - low j.2 f.1) z = (low i.2 f₀.1 - low j.2 f₀.1) z := by
    intro z
    have hl : (f₀.1 z).2 ≠ 1 → (f₀.1 z).2 ≠ -1 →
        ∀ᶠ f : XX G M in 𝓝 f₀, lower (f.1 z).2 = lower (f₀.1 z).2 := fun h1 h2 ↦
      ((continuous_at_vertex z).tendsto f₀).eventually
        (eventually_lower (im_ne_zero (f₀.2.1.1 z).2.2 h1 h2))
    by_cases zi : z ∈ i.2
    · by_cases zj : z ∈ j.2
      · refine Eventually.of_forall fun f ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, low_pos zi f.1, low_pos zj f.1, low_pos zi f₀.1,
          low_pos zj f₀.1, sub_self, sub_self]
      · filter_upwards [hl ((hi.2 z).1 zi) ((hj.2 z).2 zj)] with f hf
        rw [Pi.sub_apply, Pi.sub_apply, low_pos zi f.1, low_neg zj f.1, low_pos zi f₀.1,
          low_neg zj f₀.1, hf]
    · by_cases zj : z ∈ j.2
      · filter_upwards [hl ((hj.2 z).1 zj) ((hi.2 z).2 zi)] with f hf
        rw [Pi.sub_apply, Pi.sub_apply, low_neg zi f.1, low_pos zj f.1, low_neg zi f₀.1,
          low_pos zj f₀.1, hf]
      · refine Eventually.of_forall fun f ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, low_neg zi f.1, low_neg zj f.1, low_neg zi f₀.1,
          low_neg zj f₀.1]
  filter_upwards [eventually_all.2 h] with f hf
  exact funext hf

end Charts

/-! ## The atlas -/

namespace Voltage

section Atlas

variable {V : Type} [Fintype V] {G : SimpleGraph V} {M : Set V} {Γ : Type} [Group Γ]
  (γ : Voltage G Γ)

/-- The functions to the group: the element of a torus, and an edge to the base vertex. -/
def gau (y : V) (n : V → ℤ) (f : XX G M) : γ.Cgrp :=
  γ.tor y n * γ.ofG (γ.g y (base (depthPt f)))

theorem _root_.AsphericalHopfQuestion.Aspherical.busy_base (f : XX G M) :
    f.1 (base (depthPt f)) ≠ idle :=
  busy_of_depth (depthPt_ne_zero.1 (base_spec (depthPt f)))

/-- **The change from one function to another** does not see the base vertex. -/
theorem gau_mul_inv {f : XX G M} {y y' : V} {n n' : V → ℤ} {K : V → Prop} (hK : Together G K)
    (hf : ∀ p, f.1 p ≠ idle → K p) (hy : K y) (hy' : K y') (hn : ∀ z, n z ≠ 0 → K z)
    (hn' : ∀ z, n' z ≠ 0 → K z) :
    γ.gau y n f * (γ.gau y' n' f)⁻¹ = γ.tor y (n - n') * γ.ofG (γ.g y y') := by
  have hb := hf _ (busy_base f)
  have h3 : ∀ z, (n - n') z ≠ 0 → K z := by
    intro z hz
    by_contra h
    have h1 : n z = 0 := by
      by_contra e
      exact h (hn z e)
    have h2 : n' z = 0 := by
      by_contra e
      exact h (hn' z e)
    exact hz (by rw [Pi.sub_apply, h1, h2, sub_zero])
  have e1 : γ.tor y n = γ.tor y (n - n') * γ.tor y n' := by
    rw [← γ.tor_add hK hy h3 hn', sub_add_cancel]
  have e2 : γ.tor y' n' = MulAut.conj (γ.ofG (γ.g y' y)) (γ.tor y n') :=
    γ.tor_change hK hy' hy hn'
  have e3 : γ.g y' y * γ.g y (base (depthPt f)) = γ.g y' (base (depthPt f)) :=
    γ.g_tri (hK _ _ hy' hy) (hK _ _ hy hb) (hK _ _ hy' hb)
  have e4 : γ.g y' y = (γ.g y y')⁻¹ := γ.g_symm (hK _ _ hy hy')
  rw [gau, gau, e1, e2, ← e3, e4, MulAut.conj_apply]
  simp only [map_mul, map_inv]
  group

/-- **The atlas** of the space of tori. -/
def torusAtlas (M : Set V) : GaugeAtlas (XX G M) γ.Cgrp (V × Finset V) where
  U := chart G M
  k i f := γ.gau i.1 (low i.2 f.1) f
  isOpen := isOpen_chart
  covers f := (exists_chart f).imp fun _ h ↦ h.1
  compat i j f₀ hi hj := by
    have both : ∀ f : XX G M, f ∈ chart G M i → f ∈ chart G M j →
        γ.gau i.1 (low i.2 f.1) f * (γ.gau j.1 (low j.2 f.1) f)⁻¹ =
          γ.tor i.1 (low i.2 f.1 - low j.2 f.1) * γ.ofG (γ.g i.1 j.1) := fun f h1 h2 ↦
      γ.gau_mul_inv (K := fun p ↦ f.1 p ≠ idle) (fun _ _ ↦ close_of_busy f.2.1) (fun _ h ↦ h)
        (busy_of_chart h1) (busy_of_chart h2) (busy_of_low h1) (busy_of_low h2)
    filter_upwards [(isOpen_chart i).mem_nhds hi, (isOpen_chart j).mem_nhds hj,
      eventually_low hi hj] with f h1 h2 h3
    rw [both f h1 h2, both f₀ hi hj, h3]

theorem ev_chart {i : V × Finset V} {c : C(I, XX G M)} (h : ∀ t, c t ∈ chart G M i) :
    (γ.torusAtlas M).transport.ev c = (γ.gau i.1 (low i.2 (c 0).1) (c 0))⁻¹ *
      γ.gau i.1 (low i.2 (c 1).1) (c 1) :=
  (γ.torusAtlas M).ev_transport (i := i) (γ := c) h

/-- Transports are equal if they agree in the charts that use only vertices of `M`. -/
theorem _root_.AsphericalHopfQuestion.Aspherical.torus_ext {H : Type*} [Group H]
    {R R' : Transport (XX G M) H} (h : ∀ i : V × Finset V, (∀ z ∈ i.2, z ∈ M) →
      ∀ c : C(I, XX G M), (∀ t, c t ∈ chart G M i) → R.ev c = R'.ev c) : R = R' :=
  Transport.ext_of_cover (ι := {i : V × Finset V // ∀ z ∈ i.2, z ∈ M})
    (U := fun i ↦ chart G M i.1) (fun i ↦ isOpen_chart i.1)
    (fun f ↦ by
      obtain ⟨i, h1, h2⟩ := exists_chart f
      exact ⟨⟨i, h2⟩, h1⟩) R R' fun i c hc ↦ h i.1 i.2 c hc

/-! ## Computing transports -/

theorem isPotential_gau {Z : Type*} [TopologicalSpace Z] {F : Z → XX G M} (hF : Continuous F)
    (y : V) (n : Z → V → ℤ) (K : Z → V → Prop) (hK : ∀ z, Together G (K z))
    (hb : ∀ z p, (F z).1 p ≠ idle → K z p) (hn : ∀ z p, n z p ≠ 0 → K z p)
    (hd : ∀ z, 0 < ((F z).1 y).1)
    (h : ∀ z₀, ∃ τ : Finset V, F z₀ ∈ chart G M (y, τ) ∧
      ∀ᶠ z in 𝓝 z₀, n z - low τ (F z).1 = n z₀ - low τ (F z₀).1) :
    (γ.torusAtlas M).IsPotential F fun z ↦ γ.gau y (n z) (F z) := by
  intro z₀
  obtain ⟨τ, hτ, hz⟩ := h z₀
  have both : ∀ z, F z ∈ chart G M (y, τ) →
      γ.gau y (n z) (F z) * (γ.gau y (low τ (F z).1) (F z))⁻¹ =
        γ.tor y (n z - low τ (F z).1) * γ.ofG (γ.g y y) := fun z h1 ↦
    γ.gau_mul_inv (hK z) (hb z) (hb z y (busy_of_depth (hd z).ne'))
      (hb z y (busy_of_depth (hd z).ne')) (hn z) fun p hp ↦ hb z p (busy_of_low h1 p hp)
  refine ⟨(y, τ), hτ, γ.gau y (n z₀) (F z₀) * (γ.gau y (low τ (F z₀).1) (F z₀))⁻¹, ?_⟩
  filter_upwards [hz, (hF.tendsto z₀).eventually_mem ((isOpen_chart (y, τ)).mem_nhds hτ)]
    with z h1 h2
  change γ.gau y (n z) (F z) = γ.gau y (n z₀) (F z₀) * (γ.gau y (low τ (F z₀).1) (F z₀))⁻¹ *
    γ.gau y (low τ (F z).1) (F z)
  rw [both z₀ hτ, ← h1, ← both z h2, inv_mul_cancel_right]

theorem _root_.AsphericalHopfQuestion.Aspherical.GaugeAtlas.IsPotential.comp
    {X Z Z' C ι : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Z'] [Group C]
    {A : GaugeAtlas X C ι} {F : Z → X} {h : Z → C} (H : A.IsPotential F h) {g : Z' → Z}
    (hg : Continuous g) : A.IsPotential (F ∘ g) (h ∘ g) := fun z₀ ↦ by
  obtain ⟨i, hi, c, hc⟩ := H (g z₀)
  exact ⟨i, hi, c, (hg.tendsto z₀).eventually hc⟩

/-! ### One vertex turns -/

omit [Fintype V] in
theorem _root_.AsphericalHopfQuestion.Aspherical.together_turn {f : XX G M} {z : V}
    (hz : ∀ p, f.1 p ≠ idle → Close G z p) : Together G fun p ↦ p = z ∨ f.1 p ≠ idle := by
  intro p q hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Or.inl (hp.trans hq.symm)
  · rw [hp]
    exact hz q hq
  · rw [hq]
    exact (hz p hp).symm
  · exact close_of_busy f.2.1 hp hq

variable [DecidableEq V]

/-- **The circle of `z` turns** with constant speed, and the points of the other circles stay.  The
depths may change, but the depth of `y` stays positive. -/
theorem isPotential_turn {F : ℝ → XX G M} (hF : Continuous F) {y z : V} (θ : ℝ)
    (hd : ∀ s, 0 < ((F s).1 y).1) (hz : ∀ s p, (F s).1 p ≠ idle → Close G z p)
    (hu : ∀ s, ((F s).1 z).2 = circ (s + θ))
    (ho : ∀ s s' p, p ≠ z → ((F s).1 p).2 = ((F s').1 p).2) :
    (γ.torusAtlas M).IsPotential F fun s ↦ γ.gau y (Pi.single z (wind (s + θ))) (F s) := by
  refine γ.isPotential_gau hF y (fun s ↦ Pi.single z (wind (s + θ)))
    (fun s p ↦ p = z ∨ (F s).1 p ≠ idle) (fun s ↦ together_turn (hz s)) (fun s p h ↦ Or.inr h)
    (fun s p h ↦ ?_) hd fun s₀ ↦ ?_
  · by_contra h'
    have h2 : ¬ (p = z ∨ (F s).1 p ≠ idle) := h'
    rw [not_or] at h2
    exact h (Pi.single_eq_of_ne h2.1 _)
  obtain ⟨τ, hτ⟩ := exists_minus (F s₀).1
  refine ⟨τ, mem_chart (hd s₀) hτ, ?_⟩
  have others : ∀ s p, p ≠ z → low τ (F s).1 p = 0 := by
    intro s p hp
    by_cases h : p ∈ τ
    · rw [low_pos h, ho s s₀ p hp, (hτ p).1 h, lower_minus]
    · exact low_neg h _
  have hs : Continuous fun s : ℝ ↦ s + θ := continuous_id.add continuous_const
  have hzz : ∀ᶠ s in 𝓝 s₀, wind (s + θ) - low τ (F s).1 z =
      wind (s₀ + θ) - low τ (F s₀).1 z := by
    by_cases h : z ∈ τ
    · have h1 : circ (s₀ + θ) = -1 := (hu s₀).symm.trans ((hτ z).1 h)
      filter_upwards [(hs.tendsto s₀).eventually (eventually_wind_lower h1)] with s h2
      rw [low_pos h, low_pos h, hu, hu]
      exact h2
    · have h1 : circ (s₀ + θ) ≠ -1 := fun e ↦ h ((hτ z).2 ((hu s₀).trans e))
      filter_upwards [(hs.tendsto s₀).eventually (eventually_wind h1)] with s h2
      have h3 : wind (s + θ) = wind (s₀ + θ) := h2
      rw [low_neg h, low_neg h, h3]
  filter_upwards [hzz] with s h1
  have h2 : (Pi.single z (wind (s + θ)) : V → ℤ) - low τ (F s).1 =
      (Pi.single z (wind (s₀ + θ)) : V → ℤ) - low τ (F s₀).1 := by
    funext p
    by_cases hp : p = z
    · rw [hp, Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_same]
      exact h1
    · rw [Pi.sub_apply, Pi.sub_apply, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hp,
        others s p hp, others s₀ p hp]
  exact h2

/-- What a turn does to the function `gau`. -/
theorem gau_turn {f : XX G M} {y z : V} (hd : 0 < (f.1 y).1)
    (hz : ∀ p, f.1 p ≠ idle → Close G z p) (n : ℤ) :
    (γ.gau y (Pi.single z n) f)⁻¹ * γ.gau y (Pi.single z (n + 1)) f =
      γ.tt (base (depthPt f)) z := by
  have hK := together_turn hz
  have hy : y = z ∨ f.1 y ≠ idle := Or.inr (busy_of_depth hd.ne')
  have hb : base (depthPt f) = z ∨ f.1 (base (depthPt f)) ≠ idle := Or.inr (busy_base f)
  have hs : ∀ (m : ℤ) (p : V), (Pi.single z m : V → ℤ) p ≠ 0 → p = z ∨ f.1 p ≠ idle := by
    intro m p h
    by_contra h'
    rw [not_or] at h'
    exact h (Pi.single_eq_of_ne h'.1 _)
  have e1 : γ.tor y (Pi.single z (n + 1)) = γ.tor y (Pi.single z n) * γ.tt y z := by
    rw [Pi.single_add, γ.tor_add hK hy (hs n) (hs 1), γ.tor_single]
  rw [gau, gau, e1, γ.tt_change (hK _ _ hb hy) (hK y z hy (Or.inl rfl)) (hK _ z hb (Or.inl rfl)),
    γ.g_symm (hK _ _ hy hb), MulAut.conj_apply]
  simp only [map_inv]
  group

/-- **The transport of one turn** is the generator of `z`, seen from the base vertex. -/
theorem ev_turn {F : ℝ → XX G M} (hF : Continuous F) {y z : V} (θ : ℝ)
    (hd : ∀ s, 0 < ((F s).1 y).1) (hz : ∀ s p, (F s).1 p ≠ idle → Close G z p)
    (hu : ∀ s, ((F s).1 z).2 = circ (s + θ))
    (ho : ∀ s s' p, p ≠ z → ((F s).1 p).2 = ((F s').1 p).2) (h01 : F 1 = F 0)
    {c : C(I, XX G M)} (hc : ∀ t : I, c t = F t) :
    (γ.torusAtlas M).transport.ev c = γ.tt (base (depthPt (F 0))) z := by
  have H := (γ.isPotential_turn hF θ hd hz hu ho).comp (g := fun t : I ↦ (t : ℝ))
    continuous_subtypeVal
  have hc' : F ∘ (fun t : I ↦ (t : ℝ)) = c := funext fun t ↦ (hc t).symm
  rw [hc'] at H
  rw [(γ.torusAtlas M).ev_of_isPotential H]
  change (γ.gau y (Pi.single z (wind (0 + θ))) (F 0))⁻¹ *
    γ.gau y (Pi.single z (wind (1 + θ))) (F 1) = _
  have e : (1 : ℝ) + θ = 0 + θ + 1 := by ring
  rw [h01, e, wind_add_one]
  exact γ.gau_turn (hd 0) (hz 0) _

end Atlas

/-! ## The transport with values in the group of `M` -/

section Parts

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- The transport of `XX G M`, with values in the group with the generators in `M`. -/
def torusT (M : Set V) : Transport (XX G M) (γ.Part M) :=
  (γ.torusAtlas M).transport.push (γ.toPart M)

theorem ev_torusT (M : Set V) (c : C(I, XX G M)) :
    (γ.torusT M).ev c = γ.toPart M ((γ.torusAtlas M).transport.ev c) := rfl

/-- The inclusion. -/
def _root_.AsphericalHopfQuestion.Aspherical.incXX {M M' : Set V} (h : M ⊆ M') :
    C(XX G M, XX G M') :=
  ⟨fun f ↦ ⟨f.1, XX_mono h f.2⟩, continuous_subtypeVal.subtype_mk _⟩

theorem toPart_gau {M M' : Set V} (h : M ⊆ M') {y : V} {n : V → ℤ} (hn : ∀ z, n z ≠ 0 → z ∈ M)
    (f : XX G M) :
    γ.toPart M' (γ.gau y n (incXX h f)) = γ.inc h (γ.toPart M (γ.gau y n f)) := by
  have e1 : γ.toPart M' (γ.tor y n) = ((γ.inc h).comp (γ.toPart M)) (γ.tor y n) :=
    γ.tor_congr (fun a ↦ (γ.inc_toPart_ofG h a).symm)
      fun z hz ↦ (γ.inc_toPart_t h (Or.inl (hn z hz))).symm
  have e2 := (γ.inc_toPart_ofG h (γ.g y (base (depthPt f)))).symm
  rw [gau, gau, map_mul, map_mul, map_mul]
  exact congrArg₂ (· * ·) e1 e2

/-- **The transports for `M` and `M'` fit together.** -/
theorem torusT_inc {M M' : Set V} (h : M ⊆ M') :
    (γ.torusT M').comap (incXX h) = (γ.torusT M).push (γ.inc h) := by
  refine torus_ext fun i hi c hc ↦ ?_
  have hn : ∀ (f : XX G M) (z : V), low i.2 f.1 z ≠ 0 → z ∈ M := by
    intro f z hz
    by_contra hM
    exact hz (low_neg (fun hz' ↦ hM (hi z hz')) _)
  have h1 := γ.ev_chart hc
  have hc' : ∀ t, ((incXX h).comp c) t ∈ chart G M' i := hc
  have h2 := γ.ev_chart hc'
  rw [Transport.ev_comap, ev_torusT]
  change _ = γ.inc h (γ.toPart M ((γ.torusAtlas M).transport.ev c))
  rw [h1, h2, map_mul, map_inv, map_mul, map_inv, map_mul, map_inv]
  exact congrArg₂ (fun a b ↦ a⁻¹ * b) (γ.toPart_gau h (hn (c 0)) (c 0))
    (γ.toPart_gau h (hn (c 1)) (c 1))

end Parts

end Voltage

end

end AsphericalHopfQuestion.Aspherical
