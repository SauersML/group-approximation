/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Classes
public import LochNessFiniteQuotients.Direction.Homologous

/-!
# A homeomorphism that preserves the orientation keeps the direction of the loop

The coordinate `z` of the surface `w ^ 2 = sin (π z)` vanishes only at the point `p = (0, 0)`. So it
has a continuous logarithm on the half-plane that covers the surface without `p`, and an element `g`
of `surfaceGroup` changes the logarithm by a constant multiple of `2 π i`. This gives a homomorphism
`X` from `surfaceGroup` to the integers (`exists_log_zCoord`): `X g` says how often `z` goes round
`0` along the closed curve that belongs to `g`.

* `exists_hom_direction`: `X loop` is not `0`, and `X (φ loop) = X loop` for every automorphism `φ`
  that belongs to a lift of a homeomorphism that fixes `p` and keeps the winding numbers around `p`.
  Near `p` the coordinate `z` is `w ^ 2 / π`, up to a factor that goes to `1`. So it goes round `0`
  twice as often as `w`, and `w` is the coordinate that is used to define the winding numbers
  around `p`.
* `exists_direction`: the same for the circles, because `circleGen n` and `loop` have the same image
  in every commutative group. So a homeomorphism that fixes `p`, preserves the orientation and
  carries a circle to itself does not reverse the circle.
-/

@[expose] public section

set_option autoImplicit false

open Topology Filter

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

open PingPong

/-! ### The two coordinates near the point -/

theorem eq_basePoint_of_zCoord {q : Surface} (h : zCoord q = 0) : q = basePoint := by
  have h1 := wCoord_sq q
  rw [h, mul_zero, Complex.sin_zero] at h1
  exact Subtype.ext (Prod.ext h ((pow_eq_zero_iff two_ne_zero).1 h1))

/-- Near the point `z` is `w ^ 2 / π`, up to a factor that goes to `1`. -/
theorem tendsto_zCoord_div : Tendsto (fun q => zCoord q / (wCoord q * wCoord q)) (𝓝[≠] basePoint)
    (𝓝 (Real.pi : ℂ)⁻¹) := by
  have h1 : Tendsto zCoord (𝓝[≠] basePoint) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_zCoord.tendsto basePoint).mono_left nhdsWithin_le_nhds,
      Filter.mem_of_superset self_mem_nhdsWithin fun q hq h => hq (eq_basePoint_of_zCoord h)⟩
  have h2 := (hasDerivAt_iff_tendsto_slope.1 (hasStrictDerivAt_sine 0).hasDerivAt).comp h1
  rw [mul_zero, Complex.cos_zero, one_mul] at h2
  have h3 := h2.inv₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  refine h3.congr fun q => ?_
  change (slope (fun u : ℂ => Complex.sin (Real.pi * u)) 0 (zCoord q))⁻¹ =
    zCoord q / (wCoord q * wCoord q)
  rw [slope_def_field, ← wCoord_sq, mul_zero, Complex.sin_zero, sub_zero, sub_zero, inv_div, sq]

/-- Along a small closed curve around the point, `z` goes round `0` twice as often as `w`. -/
theorem exists_winds_zCoord : ∃ V ∈ 𝓝 basePoint, ∀ γ : unitInterval → Surface, Continuous γ →
    (∀ s, γ s ∈ V ∧ γ s ≠ basePoint) → γ 0 = γ 1 →
      (∀ m, Winds (fun s => wCoord (γ s)) m → Winds (fun s => zCoord (γ s)) (m + m)) ∧
        ∃ m, Winds (fun s => wCoord (γ s)) m := by
  have hw : wCoord basePoint = 0 := rfl
  obtain ⟨V, hV, h1⟩ := exists_winds_congr continuous_zCoord
    (continuous_wCoord.mul continuous_wCoord)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) tendsto_zCoord_div
  obtain ⟨e, he, he'⟩ := exists_wChart (x := basePoint) (cos_ne_zero_of_wCoord hw)
  refine ⟨V ∩ e.source, inter_mem hV (e.open_source.mem_nhds he), fun γ hγ hs hc =>
    ⟨fun m hm => ?_, ?_⟩⟩
  · exact h1 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc _ (hm.mul hm)
  · refine exists_winds (continuous_wCoord.comp hγ) (fun s h => (hs s).2 ?_) (congrArg wCoord hc)
    refine e.injOn (hs s).1.2 he ?_
    rw [he', he']
    exact h

/-- In every neighbourhood of the point there is a curve that goes once round the point. -/
theorem exists_small_curve {U : Set Surface} (hU : U ∈ 𝓝 basePoint) :
    ∃ γ : unitInterval → Surface, Continuous γ ∧ (∀ s, γ s ∈ U ∧ γ s ≠ basePoint) ∧ γ 0 = γ 1 ∧
      Winds (fun s => wCoord (γ s)) 1 := by
  have hw : wCoord basePoint = 0 := rfl
  obtain ⟨e, he, he'⟩ := exists_wChart (x := basePoint) (cos_ne_zero_of_wCoord hw)
  have he0 : e basePoint = 0 := (he' basePoint).trans hw
  have h2 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    have h3 : e.symm ⁻¹' U ∈ 𝓝 (e basePoint) := by
      refine (e.continuousAt_symm (e.map_source he)).preimage_mem_nhds ?_
      rw [e.left_inv he]
      exact hU
    have h4 := inter_mem (e.open_target.mem_nhds (e.map_source he)) h3
    rwa [he0] at h4
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 h2
  have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hr).ne'
  let c : unitInterval → ℂ := fun s =>
    ((r / 2 : ℝ) : ℂ) * Complex.exp (((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
  have hc : Continuous c := continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const))
  have hL : Winds c 1 := by
    refine ⟨fun s => Complex.log ((r / 2 : ℝ) : ℂ) + ((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I),
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul
        continuous_const), fun s => ?_, ?_⟩
    · change Complex.exp (Complex.log ((r / 2 : ℝ) : ℂ) + ((s : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I)) =
          ((r / 2 : ℝ) : ℂ) * Complex.exp (((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
      rw [Complex.exp_add, Complex.exp_log hr2]
    · change Complex.log ((r / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (2 * Real.pi * Complex.I) -
        (Complex.log ((r / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      rw [Complex.ofReal_one, Complex.ofReal_zero, Int.cast_one]
      ring
  have hcn : ∀ s, ‖c s‖ = r / 2 := fun s => by
    have h3 : ((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (((s : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    change ‖((r / 2 : ℝ) : ℂ) * Complex.exp (((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I))‖ = r / 2
    rw [norm_mul, h3, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
  have hcm : ∀ s, c s ∈ e.target ∩ e.symm ⁻¹' U := fun s => by
    refine hr' (mem_ball_zero_iff.2 ?_)
    rw [hcn]
    exact half_lt_self hr
  have hwc : ∀ s, wCoord (e.symm (c s)) = c s := fun s =>
    (he' _).symm.trans (e.right_inv (hcm s).1)
  have hc1 : c 0 = c 1 := by
    change ((r / 2 : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
      ((r / 2 : ℝ) : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
    rw [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, Complex.exp_two_pi_mul_I,
      Complex.exp_zero]
  refine ⟨fun s => e.symm (c s), e.continuousOn_symm.comp_continuous hc fun s => (hcm s).1,
    fun s => ⟨(hcm s).2, fun h7 => hL.ne_zero s
      ((hwc s).symm.trans ((congrArg wCoord h7).trans hw))⟩, congrArg e.symm hc1, ?_⟩
  have h5 : (fun s => wCoord (e.symm (c s))) = c := funext hwc
  change Winds (fun s => wCoord (e.symm (c s))) 1
  rw [h5]
  exact hL

/-! ### The logarithm on the half-plane -/

/-- The image of a point in the surface. -/
theorem continuous_image : Continuous fun z : Plane => (puncturedCover z).1 :=
  continuous_subtypeVal.comp isQuotientCoveringMap_punctured.continuous

/-- The coordinate `z` has a logarithm `ℓ` on the half-plane, and the elements of the group change
it by multiples of `2 π i`. -/
theorem exists_log_zCoord : ∃ (ℓ : Plane → ℂ) (X : surfaceGroup →* Multiplicative ℤ),
    Continuous ℓ ∧ (∀ z, Complex.exp (ℓ z) = zCoord (puncturedCover z).1) ∧
      ∀ g z, ℓ (g • z) - ℓ z =
        ((Multiplicative.toAdd (X g) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  have hc : Continuous fun z : Plane => zCoord (puncturedCover z).1 :=
    continuous_zCoord.comp continuous_image
  obtain ⟨ℓ, hℓ, he'⟩ := exists_log hc
    (fun z h => (puncturedCover z).2 (eq_basePoint_of_zCoord h)) outerPoint
  have he : ∀ z, Complex.exp (ℓ z) = zCoord (puncturedCover z).1 := he'
  have h1 : ∀ (g : surfaceGroup) z, Complex.exp (ℓ (g • z)) = Complex.exp (ℓ z) := fun g z => by
    rw [he, he, puncturedCover_smul]
  have h2 : ∀ (g : surfaceGroup) z, Complex.exp (ℓ (g • z) - ℓ z) = 1 := fun g z => by
    rw [Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have h3 : ∀ (g : surfaceGroup) (z w : Plane), ℓ (g • z) - ℓ z = ℓ (g • w) - ℓ w := fun g =>
    Complex.isCoveringMap_exp.const_of_comp ((hℓ.comp (continuous_const_smul g)).sub hℓ)
      (fun s t => Subtype.ext ((h2 g s).trans (h2 g t).symm))
  have h4 : ∀ g : surfaceGroup, ∃ m : ℤ,
      ℓ (g • outerPoint) - ℓ outerPoint = m * (2 * Real.pi * Complex.I) := fun g => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h1 g outerPoint)
    refine ⟨m, ?_⟩
    rw [hm]
    ring
  choose K hK using h4
  have h5 : ∀ (g : surfaceGroup) z, ℓ (g • z) - ℓ z = K g * (2 * Real.pi * Complex.I) :=
    fun g z => (h3 g z outerPoint).trans (hK g)
  have h6 : ∀ g g', K (g * g') = K g + K g' := fun g g' => by
    have e1 := h5 g (g' • outerPoint)
    have e2 := h5 g' outerPoint
    have e3 := h5 (g * g') outerPoint
    rw [mul_smul] at e3
    have e4 : ((K (g * g') : ℂ) - (K g + K g')) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination e1 + e2 - e3
    have e5 := (mul_eq_zero.1 e4).resolve_right Complex.two_pi_I_ne_zero
    exact_mod_cast sub_eq_zero.1 e5
  exact ⟨ℓ, MonoidHom.mk' (fun g => Multiplicative.ofAdd (K g)) fun g g' =>
    congrArg Multiplicative.ofAdd (h6 g g'), hℓ, he, h5⟩

/-! ### Curves near the point, seen from the half-plane -/

/-- Over every neighbourhood of the point there is a path from a point to its image under the
loop. -/
theorem exists_path_loop {N : Set Surface} (hN : N ∈ 𝓝 basePoint) :
    ∃ σ : unitInterval → Plane, Continuous σ ∧ σ 1 = loop • σ 0 ∧
      ∀ s, (puncturedCover (σ s)).1 ∈ N := by
  obtain ⟨J, z, hJ, h0, h1, h2⟩ := exists_preconnected (interior_mem_nhds.2 hN)
  let O : Set Plane := {w | (puncturedCover w).1 ∈ interior N}
  have hO : IsOpen O := isOpen_interior.preimage continuous_image
  have hC : IsOpen (connectedComponentIn O z) := hO.connectedComponentIn
  have hc : IsPathConnected (connectedComponentIn O z) :=
    hC.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 (h2 z h0))
  have hJO : J ⊆ connectedComponentIn O z := hJ.subset_connectedComponentIn h0 h2
  have j : JoinedIn (connectedComponentIn O z) z (loop • z) :=
    hc.joinedIn z (hJO h0) _ (hJO h1)
  refine ⟨fun s => j.somePath s, j.somePath.continuous, ?_, fun s => interior_subset
    (connectedComponentIn_subset O z (j.somePath_mem s))⟩
  change j.somePath 1 = loop • j.somePath 0
  rw [j.somePath.source, j.somePath.target]

/-- A connected set over a small neighbourhood of the point lies in one translate of the
horoball. -/
theorem exists_smul_mem_horoball {N : Set Surface}
    (hH : ∀ x : PuncturedSurface, x.1 ∈ N → ∃ z ∈ horoball, puncturedCover z = x) {J : Set Plane}
    (hJ : IsPreconnected J) (hJN : ∀ z ∈ J, (puncturedCover z).1 ∈ N) {z₀ : Plane} (h0 : z₀ ∈ J) :
    ∃ g : surfaceGroup, ∀ z ∈ J, g • z ∈ horoball := by
  have hcov : ∀ z ∈ J, ∃ g : surfaceGroup, g • z ∈ horoball := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hH (puncturedCover z) (hJN z hz)
    obtain ⟨g, hg⟩ := puncturedCover_eq_iff.1 e
    have hg' : g • z = w := hg
    exact ⟨g, by rw [hg']; exact hw⟩
  obtain ⟨g, hg⟩ := hcov z₀ h0
  let U : Set Plane := {z | g • z ∈ horoball}
  let V : Set Plane := ⋃ (g' : surfaceGroup) (_ : g' * g⁻¹ ∉ Subgroup.zpowers loop),
    {z | g' • z ∈ horoball}
  have hU : IsOpen U := isOpen_horoball.preimage (continuous_const_smul g)
  have hV : IsOpen V := isOpen_iUnion fun g' => isOpen_iUnion fun _ =>
    isOpen_horoball.preimage (continuous_const_smul g')
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨g', h2, h3⟩ := Set.mem_iUnion₂.1 hz'
    refine h2 (mem_zpowers_loop (z := g • z) hz ?_)
    rw [mul_smul, inv_smul_smul]
    exact h3
  have hsub : J ⊆ U ∪ V := by
    intro z hz
    obtain ⟨g', h2⟩ := hcov z hz
    by_cases h3 : g' * g⁻¹ ∈ Subgroup.zpowers loop
    · left
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h3
      refine (loop_zpow_mem_horoball i (g • z)).1 ?_
      rw [hi, mul_smul, inv_smul_smul]
      exact h2
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨g', h3, h2⟩)
  exact ⟨g, hJ.subset_left_of_subset_union hU hV hUV hsub ⟨z₀, h0, hg⟩⟩

/-! ### The direction of the loop -/

/-- **The direction of the loop.** There is a homomorphism `X` to the integers that is not trivial
on `loop`, and `X (φ loop) = X loop` if `φ` belongs to a lift of a homeomorphism that fixes the
point and keeps the winding numbers around it. -/
theorem exists_hom_direction : ∃ X : surfaceGroup →* Multiplicative ℤ, X loop ≠ 1 ∧
    ∀ {h : Surface ≃ₜ Surface} {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup},
      KeepsWinding h basePoint → h basePoint = basePoint → IsLift h k φ → X (φ loop) = X loop := by
  obtain ⟨ℓ, X, hℓ, he, hX⟩ := exists_log_zCoord
  obtain ⟨V, hV, hw⟩ := exists_winds_zCoord
  -- a path from a point to its image under `g` winds `X g` times
  have lifted : ∀ (σ : unitInterval → Plane) (g : surfaceGroup), Continuous σ → σ 1 = g • σ 0 →
      Winds (fun s => zCoord (puncturedCover (σ s)).1) (Multiplicative.toAdd (X g)) := by
    intro σ g hσ h1
    refine ⟨fun s => ℓ (σ s), hℓ.comp hσ, fun s => he (σ s), ?_⟩
    change ℓ (σ 1) - ℓ (σ 0) = _
    rw [h1]
    exact hX g (σ 0)
  refine ⟨X, fun hl => ?_, ?_⟩
  · -- a curve that goes once round the point, and its lift
    obtain ⟨N, hN, hH⟩ := exists_nhds_horoball
    obtain ⟨γ, hγ, hs, hc, h1⟩ := exists_small_curve (inter_mem hV hN)
    have h2 : Winds (fun s => zCoord (γ s)) (1 + 1) :=
      (hw γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc).1 1 h1
    let δ : unitInterval → PuncturedSurface := fun s => ⟨γ s, (hs s).2⟩
    have hδ : Continuous δ := hγ.subtype_mk _
    obtain ⟨y, hy⟩ := isQuotientCoveringMap_punctured.surjective (δ 0)
    obtain ⟨f, ⟨-, hf⟩, -⟩ :=
      isQuotientCoveringMap_punctured.isCoveringMap.existsUnique_continuousMap_lifts
        ⟨fun t : ℝ => δ (Set.projIcc 0 1 (zero_le_one' ℝ) t), hδ.comp continuous_projIcc⟩ 0 y (by
          change puncturedCover y = δ (Set.projIcc 0 1 (zero_le_one' ℝ) 0)
          rw [Set.projIcc_left]
          exact hy)
    have hf' : ∀ t : ℝ, puncturedCover (f t) = δ (Set.projIcc 0 1 (zero_le_one' ℝ) t) :=
      fun t => congrFun hf t
    obtain ⟨σ, hσ, hσγ⟩ : ∃ σ : unitInterval → Plane, Continuous σ ∧
        ∀ s, (puncturedCover (σ s)).1 = γ s :=
      ⟨fun s => f s, f.continuous.comp continuous_subtypeVal, fun s =>
        (congrArg Subtype.val (hf' s)).trans (congrArg γ (Set.projIcc_val (zero_le_one' ℝ) s))⟩
    have e2 : puncturedCover (σ 1) = puncturedCover (σ 0) :=
      Subtype.ext ((hσγ 1).trans (hc.symm.trans (hσγ 0).symm))
    obtain ⟨g, hg'⟩ := puncturedCover_eq_iff.1 e2
    have hg : σ 1 = g • σ 0 := hg'.symm
    have h3 := lifted σ g hσ hg
    have h4 : (fun s => zCoord (puncturedCover (σ s)).1) = fun s => zCoord (γ s) :=
      funext fun s => congrArg zCoord (hσγ s)
    rw [h4] at h3
    have h5 := h3.unique h2
    -- `g` is conjugate to a power of the loop
    obtain ⟨g', hg2⟩ := exists_smul_mem_horoball hH (isPreconnected_range hσ)
      (by
        rintro _ ⟨s, rfl⟩
        rw [hσγ]
        exact (hs s).1.2) (Set.mem_range_self 0)
    have a0 : g' • σ 0 ∈ horoball := hg2 _ (Set.mem_range_self 0)
    have a1 : g' • σ 1 ∈ horoball := hg2 _ (Set.mem_range_self 1)
    have a2 : (g' * g * g'⁻¹) • g' • σ 0 ∈ horoball := by
      rw [mul_smul, mul_smul, inv_smul_smul, ← hg]
      exact a1
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_loop a0 a2)
    have h6 : X g = 1 := by
      have e := congrArg X hi
      rw [map_zpow, hl, one_zpow, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at e
      exact e.symm
    rw [h6] at h5
    have h7 : (0 : ℤ) = 1 + 1 := h5
    omega
  · intro h k φ hh hp H
    have hw0 : wCoord basePoint = 0 := rfl
    have ce : ∀ q, coord basePoint q - coord basePoint basePoint = wCoord q := fun q => by
      rw [coord_of_eq hw0, hw0, sub_zero]
    obtain ⟨U, hU, hUh⟩ := hh
    have hV' : h ⁻¹' V ∈ 𝓝 basePoint :=
      h.continuous.continuousAt.preimage_mem_nhds (by rw [hp]; exact hV)
    obtain ⟨σ, hσ, hσ1, hσN⟩ := exists_path_loop (inter_mem hU (inter_mem hV hV'))
    obtain ⟨γ, hγσ⟩ : ∃ γ : unitInterval → Surface, ∀ s, γ s = (puncturedCover (σ s)).1 :=
      ⟨_, fun _ => rfl⟩
    have hγ : Continuous γ := (continuous_image.comp hσ).congr fun s => (hγσ s).symm
    have hγp : ∀ s, γ s ≠ basePoint := fun s => by
      rw [hγσ]
      exact (puncturedCover (σ s)).2
    have hγN : ∀ s, γ s ∈ U ∩ (V ∩ h ⁻¹' V) := fun s => by
      rw [hγσ]
      exact hσN s
    have hγ1 : γ 0 = γ 1 := by
      rw [hγσ, hγσ, hσ1, puncturedCover_smul]
    obtain ⟨hz, m, hm⟩ := hw γ hγ (fun s => ⟨(hγN s).2.1, hγp s⟩) hγ1
    -- the curve itself
    have a1 := lifted σ loop hσ hσ1
    have a2 : (fun s => zCoord (puncturedCover (σ s)).1) = fun s => zCoord (γ s) :=
      funext fun s => congrArg zCoord (hγσ s).symm
    rw [a2] at a1
    have a3 := a1.unique (hz m hm)
    -- its image
    have b0 : (fun s => coord basePoint (γ s) - coord basePoint basePoint) =
        fun s => wCoord (γ s) := funext fun s => ce (γ s)
    have b1 := hUh γ hγ (fun s => ⟨(hγN s).1, hγp s⟩) hγ1 m (by rw [b0]; exact hm)
    have b2 : (fun s => coord (h basePoint) (h (γ s)) - coord (h basePoint) (h basePoint)) =
        fun s => wCoord (h (γ s)) := by
      funext s
      rw [hp]
      exact ce (h (γ s))
    rw [b2] at b1
    have b3 := (hw (fun s => h (γ s)) (h.continuous.comp hγ) (fun s => ⟨(hγN s).2.2,
      fun e => hγp s (h.injective (e.trans hp.symm))⟩) (congrArg h hγ1)).1 m b1
    have b4 := lifted (fun s => k (σ s)) (φ loop) (k.continuous.comp hσ) (by
      rw [hσ1, H.map_smul])
    have b5 : (fun s => zCoord (puncturedCover (k (σ s))).1) = fun s => zCoord (h (γ s)) := by
      funext s
      rw [H.lifts, hγσ]
    rw [b5] at b4
    exact Multiplicative.toAdd.injective ((b4.unique b3).trans a3.symm)

/-- **The direction of the circles.** -/
theorem exists_direction : ∃ X : surfaceGroup →* Multiplicative ℤ, (∀ n, X (circleGen n) ≠ 1) ∧
    ∀ (n : ℕ) {h : Surface ≃ₜ Surface} {k : Plane ≃ₜ Plane} {φ : MulAut surfaceGroup},
      KeepsWinding h basePoint → h basePoint = basePoint → IsLift h k φ →
        X (φ (circleGen n)) = X (circleGen n) := by
  obtain ⟨X, h1, h2⟩ := exists_hom_direction
  refine ⟨X, fun n => ?_, fun n h k φ hh hp H => ?_⟩
  · rw [map_circleGen]
    exact h1
  · have h3 : X (φ (circleGen n)) = X (φ loop) :=
      map_circleGen (X.comp (MulEquiv.toMonoidHom φ)) n
    rw [h3, h2 hh hp H, map_circleGen]

/-- If a homeomorphism fixes the point, keeps the winding numbers around it and carries the `n`-th
circle to itself, then it does not reverse the circle: a lift maps `circleGen n` to a conjugate of
`circleGen n`, and not to a conjugate of the inverse. -/
theorem conj_eq_of_conj_eq_or_inv {n : ℕ} {h : Surface ≃ₜ Surface} {k : Plane ≃ₜ Plane}
    {φ : MulAut surfaceGroup} (hh : KeepsWinding h basePoint) (hp : h basePoint = basePoint)
    (H : IsLift h k φ) {g : surfaceGroup}
    (e : g * φ (circleGen n) * g⁻¹ = circleGen n ∨ g * φ (circleGen n) * g⁻¹ = (circleGen n)⁻¹) :
    g * φ (circleGen n) * g⁻¹ = circleGen n := by
  refine e.resolve_right fun e1 => ?_
  obtain ⟨X, h1, h2⟩ := exists_direction
  apply h1 n
  have e2 := congrArg X e1
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, h2 n hh hp H] at e2
  have e3 : Multiplicative.toAdd (X (circleGen n)) = -Multiplicative.toAdd (X (circleGen n)) :=
    congrArg Multiplicative.toAdd e2
  have e4 : Multiplicative.toAdd (X (circleGen n)) = 0 := by omega
  exact Multiplicative.toAdd.injective e4

end LochNessFiniteQuotients.HalfPlane

end
