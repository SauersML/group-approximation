/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Isometries.Apart

/-!
# Isometries of `L ^ r` are local, and they keep the order of absolute values

Let `π` be a real linear isometry of `L ^ r` onto itself, `r ≠ 2`, for real or complex functions,
and suppose that some function in `L ^ r` is different from 0 almost everywhere. Then for each
measurable set `B` there is a measurable set `A` such that `π` carries the restriction of `f` to `A`
to the restriction of `π f` to `B`, for all `f` at once (`exists_cut`).

From this it follows that `|f| ≤ |g|` gives `|π f| ≤ |π g|` (`map_norm_le`): on a set where `|π g|`
is smaller than `|π f|` the norm of `π g` would be smaller, too.

Both facts can be read off from the theorem of S. Banach and J. Lamperti. Here they are proved
directly, and the measure space need not be standard.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {m : Measure X} {r : ℝ}
  [Fact (1 ≤ ENNReal.ofReal r)]

theorem measurable_coe (f : Lp 𝕜 (ENNReal.ofReal r) m) : Measurable f :=
  (Lp.stronglyMeasurable f).measurable

/-- The image of a function without zeros has no zeros. -/
theorem ae_ne_zero_map (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0) : ∀ᵐ x ∂m, π h x ≠ 0 := by
  have hZ : MeasurableSet {x | π h x = 0} := measurable_coe (π h) (measurableSet_singleton 0)
  have h1 : IsApart m (cut hZ h) (π h) := by
    filter_upwards [ae_cut hZ h] with x hx
    by_cases hz : x ∈ {x | π h x = 0}
    · exact Or.inr hz
    · exact Or.inl (hx.2 hz)
  have h3 := h1.map hr h2 π.symm
  rw [π.symm_apply_apply] at h3
  have h4 : π.symm (cut hZ h) = 0 := by
    refine Lp.ext ?_
    filter_upwards [h3, hh, Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) m] with x a b c
    rw [c]
    exact a.resolve_right b
  have h5 : cut hZ h = 0 :=
    (π.apply_symm_apply (cut hZ h)).symm.trans ((congrArg π h4).trans (map_zero π))
  filter_upwards [ae_cut hZ h, hh, Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) m] with x a b c hx
  have h6 : cut hZ h x = h x := a.1 hx
  rw [h5, c] at h6
  exact b h6.symm

/-- **Isometries are local.** Each restriction of the images comes from a restriction. -/
theorem exists_cut (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0) {B : Set X} (hB : MeasurableSet B) :
    ∃ (A : Set X) (hA : MeasurableSet A), ∀ f, π (cut hA f) = cut hB (π f) := by
  obtain ⟨u, hu⟩ : ∃ u, u = π.symm (cut hB (π h)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = π.symm (cut hB.compl (π h)) := ⟨_, rfl⟩
  have hu' : π u = cut hB (π h) := by rw [hu, π.apply_symm_apply]
  have hv' : π v = cut hB.compl (π h) := by rw [hv, π.apply_symm_apply]
  have hap : IsApart m u v := by
    rw [hu, hv]
    exact (isApart_cut_compl hB (π h) (π h)).map hr h2 π.symm
  have hA : MeasurableSet {x | u x ≠ 0} := (measurable_coe u (measurableSet_singleton 0)).compl
  refine ⟨_, hA, fun f => ?_⟩
  have h1 : IsApart m (cut hA f) v := by
    filter_upwards [ae_cut hA f, hap] with x a b
    by_cases hx : u x = 0
    · exact Or.inl (a.2 fun k => k hx)
    · exact Or.inr (b.resolve_left hx)
  have h3 : IsApart m (cut hA.compl f) u := by
    filter_upwards [ae_cut hA.compl f] with x a
    by_cases hx : u x = 0
    · exact Or.inr hx
    · exact Or.inl (a.2 fun k => k hx)
  have h1' := h1.map hr h2 π
  have h3' := h3.map hr h2 π
  rw [hv'] at h1'
  rw [hu'] at h3'
  have hs : π (cut hA f) + π (cut hA.compl f) = π f := by rw [← map_add, cut_add_cut_compl]
  refine Lp.ext ?_
  filter_upwards [h1', h3', ae_ne_zero_map hr h2 π hh, ae_cut hB (π h), ae_cut hB.compl (π h),
    ae_cut hB (π f), Lp.coeFn_add (π (cut hA f)) (π (cut hA.compl f))] with x a b c d e g k
  rw [hs, Pi.add_apply] at k
  by_cases hx : x ∈ B
  · have h4 : π (cut hA.compl f) x = 0 := b.resolve_right (by rw [d.1 hx]; exact c)
    rw [g.1 hx, k, h4, add_zero]
  · rw [g.2 hx]
    exact a.resolve_right (by rw [e.1 hx]; exact c)

/-! ### Absolute values -/

/-- A function that is not larger than another one, but not shorter either, has the same size. -/
theorem ae_norm_eq_of_norm_le (hr : 0 < r) {u v : Lp 𝕜 (ENNReal.ofReal r) m}
    (h : ∀ᵐ x ∂m, ‖u x‖ ≤ ‖v x‖) (hn : ‖v‖ ≤ ‖u‖) : ∀ᵐ x ∂m, ‖u x‖ = ‖v x‖ := by
  have i1 := integrable_norm_rpow hr u
  have i2 := integrable_norm_rpow hr v
  have h0 : 0 ≤ᵐ[m] fun x => ‖v x‖ ^ r - ‖u x‖ ^ r := by
    filter_upwards [h] with x hx
    exact sub_nonneg.2 (Real.rpow_le_rpow (norm_nonneg _) hx hr.le)
  have h1 : ∫ x, (‖v x‖ ^ r - ‖u x‖ ^ r) ∂m = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae h0)
    rw [integral_sub i2 i1, ← norm_rpow_eq_integral hr, ← norm_rpow_eq_integral hr]
    exact sub_nonpos.2 (Real.rpow_le_rpow (norm_nonneg _) hn hr.le)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h0 (i2.sub i1)).1 h1] with x hx
  have h3 : ‖v x‖ ^ r = ‖u x‖ ^ r := sub_eq_zero.1 hx
  exact ((Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hr.ne').1 h3).symm

/-- **Isometries keep the order of absolute values.** -/
theorem map_norm_le (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0) {f g : Lp 𝕜 (ENNReal.ofReal r) m}
    (hfg : ∀ᵐ x ∂m, ‖f x‖ ≤ ‖g x‖) : ∀ᵐ x ∂m, ‖π f x‖ ≤ ‖π g x‖ := by
  have hB : MeasurableSet {x | ‖π g x‖ < ‖π f x‖} :=
    measurableSet_lt (measurable_coe (π g)).norm (measurable_coe (π f)).norm
  obtain ⟨A, hA, hcut⟩ := exists_cut hr h2 π hh hB
  have n1 : ‖cut hB (π f)‖ ≤ ‖cut hB (π g)‖ := by
    rw [← hcut, ← hcut, π.norm_map, π.norm_map]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [ae_cut hA f, ae_cut hA g, hfg] with x a b c
    by_cases hx : x ∈ A
    · rw [a.1 hx, b.1 hx]
      exact c
    · rw [a.2 hx, b.2 hx]
  have n2 : ∀ᵐ x ∂m, ‖cut hB (π g) x‖ ≤ ‖cut hB (π f) x‖ := by
    filter_upwards [ae_cut hB (π f), ae_cut hB (π g)] with x a b
    by_cases hx : x ∈ {x | ‖π g x‖ < ‖π f x‖}
    · have h3 : ‖π g x‖ < ‖π f x‖ := hx
      rw [a.1 hx, b.1 hx]
      exact h3.le
    · rw [a.2 hx, b.2 hx]
  filter_upwards [ae_norm_eq_of_norm_le hr n2 n1, ae_cut hB (π f), ae_cut hB (π g)] with x a b c
  by_contra hn
  have h3 : ‖π g x‖ < ‖π f x‖ := not_le.1 hn
  rw [b.1 h3, c.1 h3] at a
  exact h3.ne a

/-- Isometries keep equal absolute values. -/
theorem map_norm_eq (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0) {f g : Lp 𝕜 (ENNReal.ofReal r) m}
    (hfg : ∀ᵐ x ∂m, ‖f x‖ = ‖g x‖) : ∀ᵐ x ∂m, ‖π f x‖ = ‖π g x‖ := by
  filter_upwards [map_norm_le hr h2 π hh (hfg.mono fun _ => le_of_eq),
    map_norm_le hr h2 π hh (hfg.mono fun _ e => e.ge)] with x a b
  exact le_antisymm a b

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
