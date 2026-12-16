import GroupApproximation.LochNess.Products
import GroupApproximation.LochNess.Winding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Loch Ness monster surface and its mapping class group

* `Surface`: the points `(z, w)` of `ℂ × ℂ` with `w ^ 2 = sin (π z)`. This file proves that it is a
  connected surface; `Monster.lean` proves that it is orientable and has one end and infinite genus.
  So it is the Loch Ness monster surface by the classification of surfaces, which is quoted and not
  proved in Lean. The theorems are about the set of these points.
* `coord x`: a holomorphic coordinate near `x`. It is `z` if `w ≠ 0` at `x`, and `w` if `w = 0` at
  `x`.
* `KeepsWinding f x`: `f` keeps the winding numbers of all small closed curves around `x`.
* `orientationPreserving`: the group of all homeomorphisms that keep the winding numbers of all
  small closed curves around every point.
* `MappingClassGroup`: this group modulo the homeomorphisms that are isotopic to the identity.
* `isotopic_le_orientationPreserving`, `isLocal_orientationPreserving`,
  `mem_orientationPreserving_of_rotation`: what lies in the group.
* `conjugation_notMem`: the reflection `(z, w) ↦ (conj z, conj w)` does not lie in it.
-/

namespace GroupApproximation.LochNess

open Set Filter Topology

/-- The points `(z, w)` with `w ^ 2 = sin (π z)`. -/
abbrev Surface : Type := {q : ℂ × ℂ // q.2 ^ 2 = Complex.sin (Real.pi * q.1)}

/-- The coordinate `z` on the surface. -/
def zCoord (q : Surface) : ℂ := q.1.1

/-- The coordinate `w` on the surface. -/
def wCoord (q : Surface) : ℂ := q.1.2

theorem wCoord_sq (q : Surface) : wCoord q ^ 2 = Complex.sin (Real.pi * zCoord q) := q.2

theorem continuous_zCoord : Continuous zCoord := continuous_fst.comp continuous_subtype_val

theorem continuous_wCoord : Continuous wCoord := continuous_snd.comp continuous_subtype_val

/-- The point `(0, 0)`. -/
def basePoint : Surface := ⟨(0, 0), by simp⟩

open Classical in
/-- A holomorphic coordinate near `x`: `z` if `w ≠ 0` at `x`, and `w` if `w = 0` at `x`. -/
noncomputable def coord (x q : Surface) : ℂ := if wCoord x = 0 then wCoord q else zCoord q

theorem coord_of_eq {x : Surface} (h : wCoord x = 0) : coord x = wCoord := by
  funext q
  exact if_pos h

theorem coord_of_ne {x : Surface} (h : wCoord x ≠ 0) : coord x = zCoord := by
  funext q
  exact if_neg h

theorem continuous_coord (x : Surface) : Continuous (coord x) := by
  by_cases h : wCoord x = 0
  · rw [coord_of_eq h]
    exact continuous_wCoord
  · rw [coord_of_ne h]
    exact continuous_zCoord

/-! ### Charts -/

theorem cos_ne_zero_of_wCoord {x : Surface} (h : wCoord x = 0) :
    Complex.cos (Real.pi * zCoord x) ≠ 0 := by
  intro h1
  have h2 := Complex.sin_sq_add_cos_sq (Real.pi * zCoord x)
  rw [h1, ← wCoord_sq, h] at h2
  norm_num at h2

theorem hasStrictDerivAt_sine (a : ℂ) :
    HasStrictDerivAt (fun u : ℂ => Complex.sin (Real.pi * u))
      (Complex.cos (Real.pi * a) * Real.pi) a := by
  have h := (hasStrictDerivAt_id a).const_mul (Real.pi : ℂ)
  rw [mul_one] at h
  exact h.csin

/-- A function with a derivative different from `0` is a homeomorphism near the point. -/
theorem exists_localHomeo {f : ℂ → ℂ} {f' a : ℂ} (hf : HasStrictDerivAt f f' a) (h : f' ≠ 0) :
    ∃ S : OpenPartialHomeomorph ℂ ℂ, a ∈ S.source ∧ ∀ u, S u = f u :=
  ⟨(hf.hasStrictFDerivAt_equiv h).toOpenPartialHomeomorph f,
    (hf.hasStrictFDerivAt_equiv h).mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

/-- A continuous function `c` on an open set `N`, with a continuous inverse `g` on an open set `T`
of the plane, is a chart. -/
theorem exists_chart_of_inverse {c : Surface → ℂ} {N : Set Surface} (hc : ContinuousOn c N)
    (hN : IsOpen N) {T : Set ℂ} (hT : IsOpen T) {g : ℂ → ℂ × ℂ} (hg : ContinuousOn g T)
    (hgs : ∀ v ∈ T, (g v).2 ^ 2 = Complex.sin (Real.pi * (g v).1)) (hcT : ∀ q ∈ N, c q ∈ T)
    (h1 : ∀ q ∈ N, g (c q) = q.1)
    (h2 : ∀ q : Surface, ∀ v ∈ T, q.1 = g v → q ∈ N ∧ c q = v) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, e.source = N ∧ e.target = T ∧ ∀ q, e q = c q := by
  classical
  let k : ℂ → Surface := fun v => if h : v ∈ T then ⟨g v, hgs v h⟩ else basePoint
  have hk : ∀ v ∈ T, (k v).1 = g v := by
    intro v hv
    have h3 : k v = ⟨g v, hgs v hv⟩ := dif_pos hv
    rw [h3]
  let e : OpenPartialHomeomorph Surface ℂ :=
    { toFun := c
      invFun := k
      source := N
      target := T
      map_source' := fun q hq => hcT q hq
      map_target' := fun v hv => (h2 (k v) v hv (hk v hv)).1
      left_inv' := fun q hq => Subtype.ext ((hk _ (hcT q hq)).trans (h1 q hq))
      right_inv' := fun v hv => (h2 (k v) v hv (hk v hv)).2
      open_source := hN
      open_target := hT
      continuousOn_toFun := hc
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 (hg.congr hk) }
  exact ⟨e, rfl, rfl, fun _ => rfl⟩

/-- Where `w ≠ 0`, the coordinate `z` is a chart. -/
theorem exists_zChart {x : Surface} (hx : wCoord x ≠ 0) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, x ∈ e.source ∧ ∀ q, e q = zCoord q := by
  have hd : HasStrictDerivAt (fun u : ℂ => u ^ 2) (2 * wCoord x) (wCoord x) := by
    simpa using hasStrictDerivAt_pow 2 (wCoord x)
  obtain ⟨Q, hQ, hQ'⟩ := exists_localHomeo hd (mul_ne_zero two_ne_zero hx)
  have hs : Continuous fun v : ℂ => Complex.sin (Real.pi * v) :=
    Complex.continuous_sin.comp (continuous_const.mul continuous_id)
  have h0 : ∀ q : Surface, Q (wCoord q) = Complex.sin (Real.pi * zCoord q) := fun q => by
    rw [hQ', wCoord_sq]
  obtain ⟨e, he, -, he'⟩ := exists_chart_of_inverse (c := zCoord) (N := wCoord ⁻¹' Q.source)
    (T := {v | Complex.sin (Real.pi * v) ∈ Q.target})
    (g := fun v => (v, Q.symm (Complex.sin (Real.pi * v)))) continuous_zCoord.continuousOn
    (Q.open_source.preimage continuous_wCoord) (Q.open_target.preimage hs)
    (continuousOn_id.prodMk (Q.continuousOn_symm.comp hs.continuousOn fun _ hv => hv))
    (fun v hv => by
      have hv' : Complex.sin (Real.pi * v) ∈ Q.target := hv
      change (Q.symm (Complex.sin (Real.pi * v))) ^ 2 = Complex.sin (Real.pi * v)
      rw [← hQ', Q.right_inv hv'])
    (fun q hq => by
      change Complex.sin (Real.pi * zCoord q) ∈ Q.target
      rw [← h0]
      exact Q.map_source hq)
    (fun q hq => by
      rw [← h0, Q.left_inv hq]
      rfl)
    (fun q v hv hqv => by
      have h3 : zCoord q = v := congrArg Prod.fst hqv
      have h4 : wCoord q = Q.symm (Complex.sin (Real.pi * v)) := congrArg Prod.snd hqv
      have hv' : Complex.sin (Real.pi * v) ∈ Q.target := hv
      refine ⟨?_, h3⟩
      change wCoord q ∈ Q.source
      rw [h4]
      exact Q.map_target hv')
  exact ⟨e, by rw [he]; exact hQ, he'⟩

/-- Where `cos (π z) ≠ 0`, the coordinate `w` is a chart. -/
theorem exists_wChart {x : Surface} (hx : Complex.cos (Real.pi * zCoord x) ≠ 0) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, x ∈ e.source ∧ ∀ q, e q = wCoord q := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨S, hS, hS'⟩ := exists_localHomeo (hasStrictDerivAt_sine (zCoord x)) (mul_ne_zero hx hpi)
  have hs : Continuous fun v : ℂ => v ^ 2 := continuous_pow 2
  have h0 : ∀ q : Surface, S (zCoord q) = wCoord q ^ 2 := fun q => by
    rw [hS', wCoord_sq]
  obtain ⟨e, he, -, he'⟩ := exists_chart_of_inverse (c := wCoord) (N := zCoord ⁻¹' S.source)
    (T := {v | v ^ 2 ∈ S.target})
    (g := fun v => (S.symm (v ^ 2), v)) continuous_wCoord.continuousOn
    (S.open_source.preimage continuous_zCoord) (S.open_target.preimage hs)
    ((S.continuousOn_symm.comp hs.continuousOn fun _ hv => hv).prodMk continuousOn_id)
    (fun v hv => by
      change v ^ 2 = Complex.sin (Real.pi * S.symm (v ^ 2))
      have hv' : v ^ 2 ∈ S.target := hv
      have h3 := S.right_inv hv'
      rw [hS'] at h3
      exact h3.symm)
    (fun q hq => by
      change wCoord q ^ 2 ∈ S.target
      rw [← h0]
      exact S.map_source hq)
    (fun q hq => by
      rw [← h0, S.left_inv hq]
      rfl)
    (fun q v hv hqv => by
      have h3 : zCoord q = S.symm (v ^ 2) := congrArg Prod.fst hqv
      have h4 : wCoord q = v := congrArg Prod.snd hqv
      have hv' : v ^ 2 ∈ S.target := hv
      refine ⟨?_, h4⟩
      change zCoord q ∈ S.source
      rw [h3]
      exact S.map_target hv')
  exact ⟨e, by rw [he]; exact hS, he'⟩

theorem exists_chart (x : Surface) :
    ∃ e : OpenPartialHomeomorph Surface ℂ, x ∈ e.source ∧ ∀ q, e q = coord x q := by
  by_cases h : wCoord x = 0
  · rw [coord_of_eq h]
    exact exists_wChart (cos_ne_zero_of_wCoord h)
  · rw [coord_of_ne h]
    exact exists_zChart h

/-- The charts `coord x` make the surface a manifold of real dimension two. -/
noncomputable instance : ChartedSpace ℂ Surface where
  atlas := range fun x => (exists_chart x).choose
  chartAt x := (exists_chart x).choose
  mem_chart_source x := (exists_chart x).choose_spec.1
  chart_mem_atlas x := mem_range_self x

theorem eventually_ne_of_chart {x : Surface} {c : Surface → ℂ}
    (h : ∃ e : OpenPartialHomeomorph Surface ℂ, x ∈ e.source ∧ ∀ q, e q = c q) :
    ∀ᶠ y in 𝓝[≠] x, c y ≠ c x := by
  obtain ⟨e, he, he'⟩ := h
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [e.open_source.mem_nhds he] with y hy hne h1
  rw [← he', ← he'] at h1
  exact hne (e.injOn hy he h1)

/-! ### Two coordinates give the same winding numbers -/

theorem tendsto_ratio_self {x : Surface} {c : Surface → ℂ} (h : ∀ᶠ y in 𝓝[≠] x, c y ≠ c x) :
    Tendsto (fun y => (c y - c x) / (c y - c x)) (𝓝[≠] x) (𝓝 1) :=
  tendsto_const_nhds.congr' (h.mono fun _ hy => (div_self (sub_ne_zero.2 hy)).symm)

theorem tendsto_ratio {x : Surface} (hw : wCoord x ≠ 0)
    (hcos : Complex.cos (Real.pi * zCoord x) ≠ 0) :
    Tendsto (fun y => (zCoord y - zCoord x) / (wCoord y - wCoord x)) (𝓝[≠] x)
      (𝓝 ((wCoord x + wCoord x) / (Complex.cos (Real.pi * zCoord x) * Real.pi))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hz := eventually_ne_of_chart (exists_zChart hw)
  have h1 : Tendsto zCoord (𝓝[≠] x) (𝓝[≠] zCoord x) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_zCoord.tendsto x).mono_left nhdsWithin_le_nhds, hz⟩
  have h2 := (hasDerivAt_iff_tendsto_slope.1 (hasStrictDerivAt_sine (zCoord x)).hasDerivAt).comp h1
  have h3 : Tendsto (fun y => wCoord y + wCoord x) (𝓝[≠] x) (𝓝 (wCoord x + wCoord x)) :=
    ((continuous_wCoord.tendsto x).mono_left nhdsWithin_le_nhds).add_const _
  have h4 : wCoord x + wCoord x ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hw
  refine (h3.div h2 (mul_ne_zero hcos hpi)).congr' ?_
  filter_upwards [hz, h3.eventually_ne h4] with y hy hy'
  have h5 : zCoord y - zCoord x ≠ 0 := sub_ne_zero.2 hy
  change (wCoord y + wCoord x) /
    slope (fun u : ℂ => Complex.sin (Real.pi * u)) (zCoord x) (zCoord y) = _
  rw [slope_def_field, ← wCoord_sq, ← wCoord_sq,
    show wCoord y ^ 2 - wCoord x ^ 2 = (wCoord y - wCoord x) * (wCoord y + wCoord x) by ring]
  by_cases h6 : wCoord y - wCoord x = 0
  · rw [h6, zero_mul, zero_div, div_zero, div_zero]
  · field_simp

/-- Near `x`, the coordinate that belongs to `x` can replace the coordinate that belongs to `q`. -/
theorem eventually_ratio (x : Surface) : ∀ᶠ q in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧
    Tendsto (fun y => (coord q y - coord q q) / (coord x y - coord x q)) (𝓝[≠] q) (𝓝 a) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hx : wCoord x = 0
  · have hc : Continuous fun q : Surface => Complex.cos (Real.pi * zCoord q) :=
      Complex.continuous_cos.comp (continuous_const.mul continuous_zCoord)
    filter_upwards [hc.continuousAt.eventually_ne (cos_ne_zero_of_wCoord hx)] with q hq
    rw [coord_of_eq hx]
    by_cases hw : wCoord q = 0
    · rw [coord_of_eq hw]
      exact ⟨1, one_ne_zero, tendsto_ratio_self (eventually_ne_of_chart (exists_wChart hq))⟩
    · rw [coord_of_ne hw]
      refine ⟨_, div_ne_zero ?_ (mul_ne_zero hq hpi), tendsto_ratio hw hq⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero hw
  · filter_upwards [continuous_wCoord.continuousAt.eventually_ne hx] with q hq
    rw [coord_of_ne hx, coord_of_ne hq]
    exact ⟨1, one_ne_zero, tendsto_ratio_self (eventually_ne_of_chart (exists_zChart hq))⟩

/-! ### Maps that keep winding numbers -/

/-- `f` keeps the winding numbers of all small closed curves around `x`: there is a neighbourhood
`U` of `x` such that a closed curve in `U` without `x` that goes `k` times round `x` is mapped to a
curve that goes `k` times round `f x`. -/
def KeepsWinding (f : Surface → Surface) (x : Surface) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ γ : unitInterval → Surface, Continuous γ → (∀ s, γ s ∈ U ∧ γ s ≠ x) → γ 0 = γ 1 →
    ∀ k, Winds (fun s => coord x (γ s) - coord x x) k →
      Winds (fun s => coord (f x) (f (γ s)) - coord (f x) (f x)) k

theorem keepsWinding_id (x : Surface) : KeepsWinding id x :=
  ⟨univ, univ_mem, fun _ _ _ _ _ hk => hk⟩

theorem KeepsWinding.congr {f g : Surface → Surface} {x : Surface} (hg : KeepsWinding g x)
    (h : ∀ᶠ y in 𝓝 x, f y = g y) : KeepsWinding f x := by
  obtain ⟨U, hU, h1⟩ := hg
  refine ⟨_, inter_mem hU h, fun γ hγ hs hc k hk => ?_⟩
  have h2 : ∀ s, f (γ s) = g (γ s) := fun s => (hs s).1.2
  have h3 := h1 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc k hk
  rw [h.self_of_nhds]
  simpa only [h2] using h3

theorem KeepsWinding.comp {f g : Surface ≃ₜ Surface} {x : Surface} (hg : KeepsWinding g (f x))
    (hf : KeepsWinding f x) : KeepsWinding (g * f : Surface ≃ₜ Surface) x := by
  obtain ⟨U, hU, h1⟩ := hf
  obtain ⟨V, hV, h2⟩ := hg
  refine ⟨U ∩ f ⁻¹' V, inter_mem hU (f.continuous.continuousAt hV), fun γ hγ hs hc k hk => ?_⟩
  exact h2 (fun s => f (γ s)) (f.continuous.comp hγ)
    (fun s => ⟨(hs s).1.2, fun h => (hs s).2 (f.injective h)⟩) (congrArg f hc) k
    (h1 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc k hk)

theorem KeepsWinding.symm {f : Surface ≃ₜ Surface} {x : Surface} (hf : KeepsWinding f x) :
    KeepsWinding f.symm (f x) := by
  obtain ⟨U, hU, h1⟩ := hf
  obtain ⟨e, he, he'⟩ := exists_chart x
  have hN : U ∩ e.source ∈ 𝓝 (f.symm (f x)) := by
    rw [f.symm_apply_apply]
    exact inter_mem hU (e.open_source.mem_nhds he)
  refine ⟨f.symm ⁻¹' (U ∩ e.source), f.symm.continuous.continuousAt hN, fun γ hγ hs hc k hk => ?_⟩
  have hδ : Continuous fun s => f.symm (γ s) := f.symm.continuous.comp hγ
  have hne : ∀ s, f.symm (γ s) ≠ x := fun s h => (hs s).2 (by rw [← h, f.apply_symm_apply])
  have h0 : ∀ s, coord x (f.symm (γ s)) - coord x x ≠ 0 := by
    intro s h
    rw [sub_eq_zero, ← he', ← he'] at h
    exact hne s (e.injOn (hs s).1.2 he h)
  have hc' : f.symm (γ 0) = f.symm (γ 1) := congrArg f.symm hc
  obtain ⟨m, hm⟩ := exists_winds (γ := fun s => coord x (f.symm (γ s)) - coord x x)
    (((continuous_coord x).comp hδ).sub continuous_const) h0
    (congrArg (fun q => coord x q - coord x x) hc')
  have h2 := h1 _ hδ (fun s => ⟨(hs s).1.1, hne s⟩) hc' m hm
  simp only [f.apply_symm_apply] at h2
  obtain rfl : m = k := h2.unique hk
  rw [f.symm_apply_apply]
  exact hm

/-! ### Deformations keep winding numbers -/

/-- `f` keeps the winding numbers of small closed curves around `x`, seen in the coordinate `c`. -/
def KeepsWindingIn (c : Surface → ℂ) (f : Surface → Surface) (x : Surface) : Prop :=
  ∃ V ∈ 𝓝 x, ∀ γ : unitInterval → Surface, Continuous γ → (∀ s, γ s ∈ V ∧ γ s ≠ x) → γ 0 = γ 1 →
    ∀ k, Winds (fun s => coord x (γ s) - coord x x) k →
      Winds (fun s => c (f (γ s)) - c (f x)) k

/-- A map that is deformed to the identity near `x`, by maps that send no other point of `U` to the
image of `x`, keeps the winding numbers around `x`. -/
theorem keepsWinding_of_deformation {G : ℝ → Surface → Surface} {x : Surface} {U : Set Surface}
    (hU : U ∈ 𝓝 x) (hG : ContinuousOn (fun q : ℝ × Surface => G q.1 q.2) (univ ×ˢ U))
    (hi : ∀ t, ∀ y ∈ U, y ≠ x → G t y ≠ G t x) (h0 : ∀ y ∈ U, G 0 y = y) :
    KeepsWinding (G 1) x := by
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hGt : ∀ t, ContinuousOn (G t) U := fun t =>
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨mem_univ t, hy⟩
  have key : ∀ t₀, ∀ᶠ t in 𝓝 t₀, KeepsWinding (G t) x = KeepsWinding (G t₀) x := by
    intro t₀
    obtain ⟨e, he, he'⟩ := exists_chart (G t₀ x)
    have h1 : ∀ᶠ q in 𝓝 (G t₀ x), q ∈ e.source ∧ ∃ a : ℂ, a ≠ 0 ∧
        Tendsto (fun y => (coord q y - coord q q) / (coord (G t₀ x) y - coord (G t₀ x) q))
          (𝓝[≠] q) (𝓝 a) :=
      (e.open_source.eventually_mem he).and (eventually_ratio (G t₀ x))
    have h2 : ContinuousAt (fun q : ℝ × Surface => G q.1 q.2) (t₀, x) :=
      hG.continuousAt (prod_mem_nhds univ_mem hU)
    have h3 := h2.eventually h1
    rw [nhds_prod_eq, eventually_prod_iff] at h3
    obtain ⟨pa, hpa, pb, hpb, h4⟩ := h3
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpa
    have hx' : pb x := hpb.self_of_nhds
    have hQ : ∀ t ∈ Metric.ball t₀ ε,
        (KeepsWinding (G t) x ↔ KeepsWindingIn (coord (G t₀ x)) (G t) x) := by
      intro t ht
      obtain ⟨-, a, ha, hlim⟩ := h4 (hball t ht) hx'
      have hlim' : Tendsto (fun y => (coord (G t₀ x) y - coord (G t₀ x) (G t x)) /
          (coord (G t x) y - coord (G t x) (G t x))) (𝓝[≠] (G t x)) (𝓝 a⁻¹) :=
        (hlim.inv₀ ha).congr fun y => inv_div _ _
      have hcont : ∀ y y' : Surface, Continuous fun q => coord y q - coord y y' := fun y y' =>
        (continuous_coord y).sub continuous_const
      obtain ⟨V, hV, hV'⟩ := exists_winds_congr (hcont _ _) (hcont _ _) ha hlim
      obtain ⟨W, hW, hW'⟩ := exists_winds_congr (hcont _ _) (hcont _ _) (inv_ne_zero ha) hlim'
      have hGx : ContinuousAt (G t) x := (hGt t).continuousAt hU
      constructor
      · rintro ⟨V₁, hV₁, h5⟩
        refine ⟨V₁ ∩ (U ∩ G t ⁻¹' W), inter_mem hV₁ (inter_mem hU (hGx hW)),
          fun γ hγ hs hc k hk => ?_⟩
        exact hW' (fun s => G t (γ s)) ((hGt t).comp_continuous hγ fun s => (hs s).1.2.1)
          (fun s => ⟨(hs s).1.2.2, hi t _ (hs s).1.2.1 (hs s).2⟩) (congrArg (G t) hc) k
          (h5 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc k hk)
      · rintro ⟨V₁, hV₁, h5⟩
        refine ⟨V₁ ∩ (U ∩ G t ⁻¹' V), inter_mem hV₁ (inter_mem hU (hGx hV)),
          fun γ hγ hs hc k hk => ?_⟩
        exact hV' (fun s => G t (γ s)) ((hGt t).comp_continuous hγ fun s => (hs s).1.2.1)
          (fun s => ⟨(hs s).1.2.2, hi t _ (hs s).1.2.1 (hs s).2⟩) (congrArg (G t) hc) k
          (h5 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc k hk)
    have hQQ : ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε,
        KeepsWindingIn (coord (G t₀ x)) (G t) x → KeepsWindingIn (coord (G t₀ x)) (G t') x := by
      rintro t ht t' ht' ⟨V, hV, h5⟩
      refine ⟨V ∩ (U ∩ {y | pb y}), inter_mem hV (inter_mem hU hpb), fun γ hγ hs hc k hk => ?_⟩
      have h6 := h5 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc k hk
      let σ : ℝ → ℝ := fun τ => t + (projIcc 0 1 (zero_le_one' ℝ) τ : ℝ) * (t' - t)
      have hσ : Continuous σ := continuous_const.add
        ((continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ))).mul
          continuous_const)
      have hσb : ∀ τ, σ τ ∈ Metric.ball t₀ ε := fun τ =>
        (convex_ball t₀ ε).add_smul_sub_mem ht ht' (projIcc 0 1 (zero_le_one' ℝ) τ).2
      have hσ0 : σ 0 = t := by
        change t + ((projIcc 0 1 (zero_le_one' ℝ) 0 : ℝ)) * (t' - t) = t
        rw [projIcc_left]
        simp
      have hσ1 : σ 1 = t' := by
        change t + ((projIcc 0 1 (zero_le_one' ℝ) 1 : ℝ)) * (t' - t) = t'
        rw [projIcc_right]
        simp
      have hH : Continuous fun q : ℝ × unitInterval =>
          coord (G t₀ x) (G (σ q.1) (γ q.2)) - coord (G t₀ x) (G (σ q.1) x) := by
        refine ((continuous_coord _).comp ?_).sub ((continuous_coord _).comp ?_)
        · exact hG.comp_continuous
            ((hσ.comp continuous_fst).prodMk (hγ.comp continuous_snd))
            fun q => ⟨mem_univ _, (hs q.2).1.2.1⟩
        · exact hG.comp_continuous ((hσ.comp continuous_fst).prodMk continuous_const)
            fun q => ⟨mem_univ _, hxU⟩
      have h7 := Winds.homotopy (t := 0)
        (H := fun τ s => coord (G t₀ x) (G (σ τ) (γ s)) - coord (G t₀ x) (G (σ τ) x)) hH
        (fun τ s h => by
          change coord (G t₀ x) (G (σ τ) (γ s)) - coord (G t₀ x) (G (σ τ) x) = 0 at h
          rw [sub_eq_zero, ← he', ← he'] at h
          exact hi (σ τ) (γ s) (hs s).1.2.1 (hs s).2
            (e.injOn (h4 (hball _ (hσb τ)) (hs s).1.2.2).1 (h4 (hball _ (hσb τ)) hx').1 h))
        (fun τ => by simp only [hc]) (k := k) (by simpa only [hσ0] using h6) 1
      simpa only [hσ1] using h7
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    have ht₀ : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
    exact propext (((hQ t ht).trans ⟨hQQ t ht t₀ ht₀, hQQ t₀ ht₀ t ht⟩).trans (hQ t₀ ht₀).symm)
  have h1 : KeepsWinding (G 1) x = KeepsWinding (G 0) x :=
    ((IsLocallyConstant.iff_eventually_eq fun t => KeepsWinding (G t) x).2
      key).apply_eq_of_preconnectedSpace 1 0
  rw [h1]
  refine (keepsWinding_id x).congr ?_
  filter_upwards [hU] with y hy
  exact h0 y hy

/-! ### The group and the mapping class group -/

/-- **The homeomorphisms that preserve the orientation**: they keep the winding numbers of all small
closed curves around every point. -/
def orientationPreserving : Subgroup (Surface ≃ₜ Surface) where
  carrier := {h | ∀ x, KeepsWinding h x}
  one_mem' := keepsWinding_id
  mul_mem' := fun {g h} hg hh x => (hg (h x)).comp (hh x)
  inv_mem' := fun {h} hh y => by
    have h1 := (hh (h.symm y)).symm
    rw [h.apply_symm_apply] at h1
    exact h1

/-- The group is given by a local condition. -/
theorem isLocal_orientationPreserving : IsLocal orientationPreserving := by
  intro h hh x
  obtain ⟨g, hg, h1⟩ := hh x
  exact (hg x).congr h1

/-- A homeomorphism that is isotopic to the identity preserves the orientation. -/
theorem isotopic_le_orientationPreserving :
    isotopic (∅ : Set Surface) ≤ orientationPreserving := by
  rintro h ⟨F, hF, F0, F1, -⟩ x
  have h1 : KeepsWinding (fun y => F (projIcc 0 1 (zero_le_one' ℝ) 1) y) x :=
    keepsWinding_of_deformation (G := fun t y => F (projIcc 0 1 (zero_le_one' ℝ) t) y) univ_mem
      (hF.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
        continuous_snd)).continuousOn
      (fun t y _ hy hxy => hy ((F _).injective hxy))
      (fun y _ => by
        rw [projIcc_left]
        change F 0 y = y
        rw [F0]
        rfl)
  refine h1.congr (Eventually.of_forall fun y => ?_)
  rw [projIcc_right]
  change h y = F 1 y
  rw [F1]

/-- **Twists preserve the orientation.** `e` maps an open part of the surface onto a part of the
plane that is unchanged by all rotations, for example a ring. In this picture `h` turns the circle
of radius `r` by the angle `ρ r`. Outside a closed set `K` in the domain of `e`, `h` is the
identity. -/
theorem mem_orientationPreserving_of_rotation {h : Surface ≃ₜ Surface}
    (e : OpenPartialHomeomorph Surface ℂ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) {K : Set Surface}
    (hK : IsClosed K) (hKe : K ⊆ e.source) (hh : h ∈ supportedIn K)
    (hrot : ∀ v ∈ e.target, ∀ θ : ℝ, v * Complex.exp (θ * Complex.I) ∈ e.target)
    (hhe : ∀ x ∈ e.source, h x = e.symm (e x * Complex.exp (ρ ‖e x‖ * Complex.I))) :
    h ∈ orientationPreserving := by
  intro x
  by_cases hx : x ∈ e.source
  · let f : ℝ → ℂ → ℂ := fun t v => v * Complex.exp ((t * ρ ‖v‖ : ℝ) * Complex.I)
    have hf : Continuous fun q : ℝ × ℂ => f q.1 q.2 :=
      continuous_snd.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_fst.mul (hρ.comp continuous_snd.norm))).mul continuous_const))
    have hn : ∀ t v, ‖f t v‖ = ‖v‖ := fun t v => by
      change ‖v * _‖ = ‖v‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfi : ∀ t v v', f t v = f t v' → v = v' := by
      intro t v v' hv
      have h1 : ‖v‖ = ‖v'‖ := by rw [← hn t v, hv, hn]
      change v * Complex.exp ((t * ρ ‖v‖ : ℝ) * Complex.I) =
        v' * Complex.exp ((t * ρ ‖v'‖ : ℝ) * Complex.I) at hv
      rw [h1] at hv
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hv
    have hft : ∀ t, ∀ y ∈ e.source, f t (e y) ∈ e.target := fun t y hy =>
      hrot _ (e.map_source hy) _
    have hd := keepsWinding_of_deformation (G := fun t y => e.symm (f t (e y)))
      (e.open_source.mem_nhds hx)
      (e.continuousOn_symm.comp
        (hf.comp_continuousOn (continuousOn_fst.prodMk
          (e.continuousOn.comp continuousOn_snd fun q hq => hq.2)))
        fun q hq => hft q.1 q.2 hq.2)
      (fun t y hy hyx hxy => hyx (e.injOn hy hx
        (hfi t _ _ (e.symm.injOn (hft t y hy) (hft t x hx) hxy))))
      (fun y hy => by
        change e.symm (e y * Complex.exp (((0 : ℝ) * ρ ‖e y‖ : ℝ) * Complex.I)) = y
        rw [zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, e.left_inv hy])
    refine hd.congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change h y = e.symm (e y * Complex.exp (((1 : ℝ) * ρ ‖e y‖ : ℝ) * Complex.I))
    rw [one_mul, hhe y hy]
  · refine (keepsWinding_id x).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h1 => hx (hKe h1)] with y hy
    exact hh y hy

/-! ### A reflection does not preserve the orientation -/

/-- The map `(z, w) ↦ (conj z, conj w)`. -/
noncomputable def conjFun (q : Surface) : Surface :=
  ⟨(starRingEnd ℂ (zCoord q), starRingEnd ℂ (wCoord q)), by
    change starRingEnd ℂ (wCoord q) ^ 2 = Complex.sin (Real.pi * starRingEnd ℂ (zCoord q))
    rw [← map_pow, wCoord_sq, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]⟩

theorem conjFun_conjFun (q : Surface) : conjFun (conjFun q) = q :=
  Subtype.ext (Prod.ext (Complex.conj_conj _) (Complex.conj_conj _))

theorem continuous_conjFun : Continuous conjFun :=
  ((Complex.continuous_conj.comp continuous_zCoord).prodMk
    (Complex.continuous_conj.comp continuous_wCoord)).subtype_mk _

/-- The reflection `(z, w) ↦ (conj z, conj w)` of the surface. -/
noncomputable def conjugation : Surface ≃ₜ Surface where
  toFun := conjFun
  invFun := conjFun
  left_inv := conjFun_conjFun
  right_inv := conjFun_conjFun
  continuous_toFun := continuous_conjFun
  continuous_invFun := continuous_conjFun

/-- **The reflection does not preserve the orientation.** So `orientationPreserving` is not the
group of all homeomorphisms. -/
theorem conjugation_notMem : conjugation ∉ orientationPreserving := by
  intro h
  obtain ⟨U, hU, h1⟩ := h basePoint
  have hw : wCoord basePoint = 0 := rfl
  have hfix : conjugation basePoint = basePoint :=
    Subtype.ext (Prod.ext (map_zero (starRingEnd ℂ)) (map_zero (starRingEnd ℂ)))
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
  -- the curve that goes once round the point, in the coordinate `w`
  let c : unitInterval → ℂ := fun s =>
    ((r / 2 : ℝ) : ℂ) * Complex.exp (((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
  have hc : Continuous c := continuous_const.mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const))
  have hL : Winds c 1 := by
    refine ⟨fun s => Complex.log ((r / 2 : ℝ) : ℂ) + ((s : ℝ) : ℂ) * (2 * Real.pi * Complex.I),
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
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
  have h4 : (fun s => coord basePoint (e.symm (c s)) - coord basePoint basePoint) = c := by
    funext s
    rw [coord_of_eq hw, hw, hwc, sub_zero]
  have h5 : (fun s => coord (conjugation basePoint) (conjugation (e.symm (c s))) -
      coord (conjugation basePoint) (conjugation basePoint)) = fun s => starRingEnd ℂ (c s) := by
    funext s
    rw [hfix, coord_of_eq hw, hw, sub_zero]
    change starRingEnd ℂ (wCoord (e.symm (c s))) = starRingEnd ℂ (c s)
    rw [hwc]
  have h6 : Winds (fun s => coord (conjugation basePoint) (conjugation (e.symm (c s))) -
      coord (conjugation basePoint) (conjugation basePoint)) 1 :=
    h1 (fun s => e.symm (c s)) (e.continuousOn_symm.comp_continuous hc fun s => (hcm s).1)
      (fun s => ⟨(hcm s).2, fun h7 => hL.ne_zero s
        ((hwc s).symm.trans ((congrArg wCoord h7).trans hw))⟩)
      (congrArg e.symm hc1) 1 (by rw [h4]; exact hL)
  rw [h5] at h6
  have h7 : (1 : ℤ) = -1 := h6.unique hL.conj
  omega

/-- **The mapping class group of the surface**: the homeomorphisms that preserve the orientation,
modulo those that are isotopic to the identity. -/
abbrev MappingClassGroup : Type :=
  orientationPreserving ⧸ (isotopic (∅ : Set Surface)).subgroupOf orientationPreserving

/-! ### The surface is connected -/

/-- A square root of `sin (π z)` that is continuous on the closed upper half-plane. -/
noncomputable def root (u : ℂ) : ℂ :=
  (Complex.I / 2) ^ (2⁻¹ : ℂ) * Complex.exp (-(Real.pi * u * Complex.I) / 2) *
    (1 - Complex.exp (2 * (Real.pi * u * Complex.I))) ^ (2⁻¹ : ℂ)

theorem root_sq (u : ℂ) : root u ^ 2 = Complex.sin (Real.pi * u) := by
  have h1 : Complex.exp (-(Real.pi * u * Complex.I) / 2) ^ 2 =
      Complex.exp (-(Real.pi * u * Complex.I)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (-(Real.pi * u * Complex.I)) *
      Complex.exp (2 * (Real.pi * u * Complex.I)) = Complex.exp (Real.pi * u * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h3 := Complex.two_sin (Real.pi * u)
  rw [neg_mul] at h3
  unfold root
  rw [mul_pow, mul_pow, h1, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]
  linear_combination (-1 / 2 : ℂ) * h3 - (Complex.I / 2) * h2

theorem root_zero : root 0 = 0 := by
  have h := root_sq 0
  rw [mul_zero, Complex.sin_zero] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 h

theorem continuousOn_root : ContinuousOn root {u | 0 ≤ u.im} := by
  intro u hu
  have hu' : 0 ≤ u.im := hu
  have hc : Continuous fun v : ℂ => Real.pi * v * Complex.I :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h1 : (Complex.exp (2 * (Real.pi * u * Complex.I))).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have h2 : (2 * (Real.pi * u * Complex.I)).re = -(2 * (Real.pi * u.im)) := by
      simp
    rw [h2]
    have := mul_nonneg Real.pi_pos.le hu'
    linarith
  have h4 : 0 < (2⁻¹ : ℂ).re := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    norm_num
  have h3 : ContinuousAt (fun v : ℂ => (1 - Complex.exp (2 * (Real.pi * v * Complex.I))) ^
      (2⁻¹ : ℂ)) u := by
    refine ContinuousAt.comp (g := fun v : ℂ => v ^ (2⁻¹ : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl ?_) h4) ?_
    · rw [Complex.sub_re, Complex.one_re]
      linarith
    · exact (continuous_const.sub
        (Complex.continuous_exp.comp (continuous_const.mul hc))).continuousAt
  exact ((continuousAt_const.mul
    (Complex.continuous_exp.comp (hc.neg.div_const 2)).continuousAt).mul h3).continuousWithinAt

/-- There is a point over every `u`. -/
theorem exists_zCoord_eq (u : ℂ) : ∃ q : Surface, zCoord q = u :=
  ⟨⟨(u, root u), root_sq u⟩, rfl⟩

/-- `p` is the only point over `0`. -/
theorem eq_basePoint {q : Surface} (h : zCoord q = 0) : q = basePoint := by
  have h1 := wCoord_sq q
  rw [h, mul_zero, Complex.sin_zero] at h1
  exact Subtype.ext (Prod.ext h (pow_eq_zero_iff two_ne_zero |>.1 h1))

/-- Paths in the closed upper half-plane lift to the surface, with any given start. -/
theorem exists_lift_upper (q : Surface) {u : ℝ → ℂ} (hu : Continuous u) (h0 : u 0 = zCoord q)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im) :
    ∃ f : ℝ → Surface, ContinuousOn f (Icc 0 1) ∧ f 0 = q ∧ ∀ t, zCoord (f t) = u t := by
  obtain ⟨ε, hε, hqε⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ wCoord q = ε * root (zCoord q) := by
    have h1 : wCoord q ^ 2 = root (zCoord q) ^ 2 := by rw [root_sq, wCoord_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨1, one_pow 2, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_mul]⟩
  let f : ℝ → Surface := fun t => ⟨(u t, ε * root (u t)), by
    change (ε * root (u t)) ^ 2 = Complex.sin (Real.pi * u t)
    rw [mul_pow, hε, one_mul, root_sq]⟩
  refine ⟨f, ?_, Subtype.ext (Prod.ext h0 ?_), fun _ => rfl⟩
  · exact IsInducing.subtypeVal.continuousOn_iff.2 (hu.continuousOn.prodMk
      (continuousOn_const.mul (continuousOn_root.comp hu.continuousOn hi)))
  · change ε * root (u 0) = wCoord q
    rw [h0, hqε]

/-- The map `(z, w) ↦ (-z, a w)` for `a ^ 2 = -1`. -/
noncomputable def turn (a : ℂ) (ha : a ^ 2 = -1) (q : Surface) : Surface :=
  ⟨(-zCoord q, a * wCoord q), by
    change (a * wCoord q) ^ 2 = Complex.sin (Real.pi * -zCoord q)
    rw [mul_pow, ha, wCoord_sq, mul_neg, Complex.sin_neg, neg_one_mul]⟩

theorem continuous_turn (a : ℂ) (ha : a ^ 2 = -1) : Continuous (turn a ha) :=
  (continuous_zCoord.neg.prodMk (continuous_const.mul continuous_wCoord)).subtype_mk _

/-- Paths in the closed lower half-plane lift to the surface, with any given start. -/
theorem exists_lift_lower (q : Surface) {u : ℝ → ℂ} (hu : Continuous u) (h0 : u 0 = zCoord q)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, (u t).im ≤ 0) :
    ∃ f : ℝ → Surface, ContinuousOn f (Icc 0 1) ∧ f 0 = q ∧ ∀ t, zCoord (f t) = u t := by
  have h2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
  obtain ⟨f, hf, hf0, hfu⟩ := exists_lift_upper (turn Complex.I Complex.I_sq q) hu.neg
    (by
      change -u 0 = -zCoord q
      rw [h0])
    (fun t ht => by
      change 0 ≤ (-u t).im
      rw [Complex.neg_im]
      linarith [hi t ht])
  refine ⟨fun t => turn (-Complex.I) h2 (f t), (continuous_turn _ h2).comp_continuousOn hf, ?_,
    fun t => ?_⟩
  · change turn (-Complex.I) h2 (f 0) = q
    rw [hf0]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change - -zCoord q = zCoord q
      rw [neg_neg]
    · change -Complex.I * (Complex.I * wCoord q) = wCoord q
      linear_combination (-wCoord q) * Complex.I_sq
  · change -zCoord (f t) = u t
    rw [hfu]
    exact neg_neg (u t)

/-- Radial paths lift to the surface, with any given start. -/
theorem exists_lift_radial (q : Surface) {l : ℝ → ℝ} (hl : Continuous l) (h0 : l 0 = 1)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ l t) :
    ∃ f : ℝ → Surface, ContinuousOn f (Icc 0 1) ∧ f 0 = q ∧ ∀ t, zCoord (f t) = l t * zCoord q := by
  have hu : Continuous fun t => (l t : ℂ) * zCoord q :=
    (Complex.continuous_ofReal.comp hl).mul continuous_const
  have hu0 : (l 0 : ℂ) * zCoord q = zCoord q := by rw [h0, Complex.ofReal_one, one_mul]
  rcases le_total 0 (zCoord q).im with hq | hq
  · refine exists_lift_upper q hu hu0 fun t ht => ?_
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (hi t ht) hq
  · refine exists_lift_lower q hu hu0 fun t ht => ?_
    rw [Complex.im_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hi t ht) hq

theorem joined_basePoint (q : Surface) : Joined q basePoint := by
  obtain ⟨f, hf, hf0, hfu⟩ := exists_lift_radial q (l := fun t => 1 - t)
    (continuous_const.sub continuous_id) (sub_zero 1) (fun t ht => sub_nonneg.2 ht.2)
  refine ⟨Path.ofLine hf hf0 (eq_basePoint ?_)⟩
  rw [hfu, sub_self, Complex.ofReal_zero, zero_mul]

instance : PathConnectedSpace Surface where
  nonempty := ⟨basePoint⟩
  joined x y := (joined_basePoint x).trans (joined_basePoint y).symm

end GroupApproximation.LochNess
