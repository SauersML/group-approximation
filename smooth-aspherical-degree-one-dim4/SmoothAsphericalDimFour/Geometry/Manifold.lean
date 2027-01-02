/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Beta
public import SmoothAsphericalDimFour.Geometry.WLevel
public import SmoothAsphericalDimFour.Smooth.Local
public import SmoothAsphericalDimFour.Smooth.Reflected

/-!
# The smooth 4-manifold around `W`, with its mirrors (`prop:W` (a), smooth part)

`exists_manifold`: there is a smooth manifold `W⁺` (a submanifold of the vector space) that contains the
compact set `W₀ = {g ≥ 0, Στ = 1, h = 0}`, on which the functions `g` of the faces form a regular
family.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped Manifold BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- Surjectivity of a continuous family of linear maps is an open condition. -/
theorem eventually_surjective {E G Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace Y] {L : Y → E →L[ℝ] G} {y₀ : Y} (hL : ContinuousAt L y₀)
    (h : Function.Surjective (L y₀)) : ∀ᶠ y in 𝓝 y₀, Function.Surjective (L y) := by
  obtain ⟨S, hS⟩ := (L y₀).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h)
  set S' : G →L[ℝ] E := LinearMap.toContinuousLinearMap S with hS'
  have h0 : (L y₀).comp S' = ContinuousLinearMap.id ℝ G :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun hS x
  have hc : ContinuousAt (fun y => ((L y).comp S').det) y₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hL.clm_comp continuousAt_const)
  have h1 : ((L y₀).comp S').det ≠ 0 := by
    rw [h0, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_ne_zero
  filter_upwards [hc.eventually_ne h1] with y hy x
  have hsur := (LinearMap.equivOfDetNeZero (((L y).comp S') : G →ₗ[ℝ] G) hy).surjective
  obtain ⟨z, hz⟩ := hsur x
  exact ⟨S' z, hz⟩

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

theorem contDiff_gfun (q : Face (D.P1 ε R ν)) : ContDiff ℝ ∞ (D.gfun t q) := by
  have e : D.gfun t q = fun x => D.gfun t q 0 - D.dm q x := by
    funext x
    rw [← D.gfun_add, zero_add]
  rw [e]
  exact contDiff_const.sub (D.dm q).contDiff

theorem fderiv_gfun (q : Face (D.P1 ε R ν)) (x u : E) :
    fderiv ℝ (D.gfun t q) x u = -D.dm q u := by
  have e : D.gfun t q = fun x => D.gfun t q 0 - D.dm q x := by
    funext x
    rw [← D.gfun_add, zero_add]
  rw [e, ((D.dm q).hasFDerivAt.const_sub _).fderiv]
  rfl

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

/-- `W` with its mirrors. -/
def W₀ (r : ℝ) (n : X → X → ℤ) : Set E := {p | p ∈ D.Theta ε R ν t 0 r ∧ T.height r n p = 0}

theorem Theta_zero_subset (hδ : 0 ≤ δ) (r : ℝ) : D.Theta ε R ν t 0 r ⊆ D.Theta ε R ν t δ r :=
  fun _ hp => ⟨⟨hp.1.1, fun q => le_trans (by linarith) (hp.1.2 q)⟩, hp.2⟩

theorem isCompact_W₀ (hc : IsCompact (poly (D.P1 ε R ν))) (hδ : 0 ≤ δ) (hr0 : 0 < r)
    (hr : 8 * r ≤ T.ρ) {n : X → X → ℤ}
    (hn : ∀ a b c, D.Simp {a, b, c} → n a c = n a b + n b c) : IsCompact (T.W₀ r n) := by
  have hΘ := D.isCompact_Theta (t := t) (δ := 0) hc r
  have hcont : ContinuousOn (T.height r n) (D.Theta ε R ν t 0 r) := by
    intro p hp
    obtain ⟨f, hf, hfe⟩ := T.height_smooth hr0 hr hn (Theta_zero_subset hδ r hp)
    have h1 : ContinuousWithinAt (fun x => (f x : AddCircle (1 : ℝ))) (D.Theta ε R ν t 0 r) p :=
      (continuous_quotient_mk'.continuousAt.comp hf.self_of_nhds.continuousAt).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (hfe.self_of_nhds (Theta_zero_subset hδ r hp))
    filter_upwards [nhdsWithin_le_nhds hfe, self_mem_nhdsWithin] with x hx hxm
    exact hx (Theta_zero_subset hδ r hxm)
  have hcl : IsClosed (T.W₀ r n) :=
    hcont.preimage_isClosed_of_isClosed hΘ.isClosed isClosed_singleton
  exact hΘ.of_isClosed_subset hcl fun p hp => hp.1

/-- **The manifold `W⁺`.** -/
theorem exists_manifold (hδ : 0 < δ) (hr0 : 0 < r) (hr : 8 * r ≤ T.ρ) {n : X → X → ℤ}
    (hn : ∀ a b c, D.Simp {a, b, c} → n a c = n a b + n b c)
    (ht : 0 < t) (ht1 : t ≤ 1) (hδt : δ < t ^ (Module.finrank ℝ E + 1))
    (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1)
    (hch : ∀ S, D.Simp S → ∀ x ∈ poly (D.cons ε R ν S),
      (∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q x) →
      (∀ q : Face (D.P1 ε R ν), D.gfun t q x = 0 → ∀ v ∈ S, D.OnPlane v q.1) ∧
        ∀ q q' : Face (D.P1 ε R ν), D.gfun t q x = 0 → D.gfun t q' x = 0 →
          q.1 ⊆ q'.1 ∨ q'.1 ⊆ q.1)
    {d : ℕ} (hd : d + 2 = Module.finrank ℝ E) :
    ∃ (W : Set E) (c : ∀ z : W, Smooth.SliceChart E (ℝ × ℝ) W d)
      (hz : ∀ z : W, (z : E) ∈ (c z).e.source),
      T.W₀ r n ⊆ W ∧ W ⊆ T.WW r n ∧
      (letI := Smooth.SliceChart.chartedSpace c hz
       Smooth.IsRegularFamily (EuclideanSpace ℝ (Fin d))
         fun (q : Face (D.P1 ε R ν)) (w : W) => D.gfun t q w.1) := by
  classical
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  have hdF : d + Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, ← hd]
  set raw : Set E := {p | (∀ c, D.P1 ε R ν c p < 1) ∧
    (∀ q : Face (D.P1 ε R ν), -δ < D.gfun t q p) ∧ D.tauSum r p = 1 ∧ T.height r n p = 0}
    with hraw
  have hW0raw : T.W₀ r n ⊆ raw := by
    intro p hp
    refine ⟨D.lt_one_of_mem_PP ht ht1 (pow_pos ht _) hc (hpt ∅ D.empty) hp.1.1,
      fun q => lt_of_lt_of_le (by linarith) (hp.1.1.2 q), hp.1.2, hp.2⟩
  have loc : ∀ p ∈ T.W₀ r n, ∃ (V : Set E) (f : E → ℝ × ℝ), IsOpen V ∧ p ∈ V ∧
      (∀ x ∈ V, ContDiffAt ℝ ∞ f x) ∧ (∀ x ∈ V, x ∈ raw ↔ f x = 0) ∧
      ∀ x ∈ V, ∀ (a : ℝ × ℝ) (cq : Face (D.P1 ε R ν) → ℝ), ∃ u : E, fderiv ℝ f x u = a ∧
        ∀ q, D.gfun t q x = 0 → -D.dm q u = cq q := by
    intro p hp
    have hpδ := Theta_zero_subset hδ.le r hp.1
    obtain ⟨h, hh, hhe⟩ := T.height_smooth hr0 hr hn hpδ
    have hpraw := hW0raw hp
    have hh0 : (h p : AddCircle (1 : ℝ)) = 0 := by
      rw [← hhe.self_of_nhds hpδ, hp.2]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 hh0
    rw [zsmul_eq_mul, mul_one] at hk
    set h' : E → ℝ := fun x => h x - (k : ℝ) with hh'
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩
    have hh's : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ h' x := hh.mono fun x hx => hx.sub contDiffAt_const
    have hh'e : ∀ᶠ x in 𝓝 p, x ∈ D.Theta ε R ν t δ r →
        T.height r n x = (h' x : AddCircle (1 : ℝ)) := hhe.mono fun x hx hxm => by
      rw [hx hxm, hh', AddCircle.coe_sub, hk0, sub_zero]
    have hh'p : h' p = 0 := by rw [hh']; change h p - (k : ℝ) = 0; rw [hk, sub_self]
    set f : E → ℝ × ℝ := fun x => (D.tauSum r x - 1, h' x) with hf
    set J : Finset (Face (D.P1 ε R ν)) := Finset.univ.filter fun q => D.gfun t q p = 0 with hJ
    set L : E → E →L[ℝ] (ℝ × ℝ) × (J → ℝ) := fun x =>
      (fderiv ℝ f x).prod (ContinuousLinearMap.pi fun q : J => -D.dm q.1) with hL
    have hfs : ∀ x, ContDiffAt ℝ ∞ h' x → ContDiffAt ℝ ∞ f x := fun x hx =>
      ((D.contDiff_tauSum r).contDiffAt.sub contDiffAt_const).prodMk hx
    have hfd : ∀ x, ContDiffAt ℝ ∞ h' x → ∀ u,
        fderiv ℝ f x u = (fderiv ℝ (D.tauSum r) x u, fderiv ℝ h' x u) := by
      intro x hx u
      have h1 : HasFDerivAt (fun x => D.tauSum r x - 1) (fderiv ℝ (D.tauSum r) x) x :=
        ((((D.contDiff_tauSum r).differentiable (by simp)) x).hasFDerivAt).sub_const 1
      have h2 : HasFDerivAt h' (fderiv ℝ h' x) x := (hx.differentiableAt (by simp)).hasFDerivAt
      have h3 : HasFDerivAt f ((fderiv ℝ (D.tauSum r) x).prod (fderiv ℝ h' x)) x := h1.prodMk h2
      rw [h3.fderiv]
      rfl
    have hsurp : Function.Surjective (L p) := by
      rintro ⟨⟨a, b⟩, cq⟩
      obtain ⟨u, h1, h2, h3⟩ := T.exists_direction hδ hr0 hr n ht ht1 hδt hc hpt hch hp.1
        hh's.self_of_nhds hh'e a b
        (fun q => if hq : q ∈ J then -cq ⟨q, hq⟩ else 0)
      refine ⟨u, Prod.ext ?_ (funext fun q => ?_)⟩
      · change fderiv ℝ f p u = (a, b)
        rw [hfd p hh's.self_of_nhds, h1, h2]
      · change -D.dm q.1 u = cq q
        have hq : D.gfun t q.1 p = 0 := (Finset.mem_filter.1 q.2).2
        rw [h3 q.1 hq, dif_pos q.2, neg_neg]
    have hLc : ContinuousAt L p := by
      have h1 : ContinuousAt (fderiv ℝ f) p :=
        (hfs p hh's.self_of_nhds).continuousAt_fderiv (by simp)
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
        (h1.prodMk continuousAt_const)
    have e1 : ∀ᶠ x in 𝓝 p, Function.Surjective (L x) := eventually_surjective hLc hsurp
    have e2 : ∀ᶠ x in 𝓝 p, ∀ c, D.P1 ε R ν c x < 1 := eventually_all.2 fun c =>
      ((D.P1 ε R ν c).continuous_of_finiteDimensional.tendsto p).eventually_lt_const (hpraw.1 c)
    have e3 : ∀ᶠ x in 𝓝 p, ∀ q : Face (D.P1 ε R ν), -δ < D.gfun t q x :=
      eventually_all.2 fun q =>
        ((D.continuous_gfun q).tendsto p).eventually_const_lt (hpraw.2.1 q)
    have e4 : ∀ᶠ x in 𝓝 p, ∀ q : Face (D.P1 ε R ν), D.gfun t q x = 0 → q ∈ J := by
      refine eventually_all.2 fun q => ?_
      by_cases hq : D.gfun t q p = 0
      · exact Eventually.of_forall fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩
      exact (((D.continuous_gfun q).tendsto p).eventually_ne hq).mono fun _ h h0 => absurd h0 h
    have e5 : ∀ᶠ x in 𝓝 p, |h' x| < 1 := by
      have : ContinuousAt (fun x => |h' x|) p := hh's.self_of_nhds.continuousAt.abs
      refine this.tendsto.eventually_lt_const ?_
      rw [hh'p, abs_zero]
      exact one_pos
    have hall := (e1.and (e2.and (e3.and (e4.and (e5.and (hh's.and hh'e))))))
    obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 hall
    refine ⟨V, f, hVo, hpV, fun x hx => hfs x (hV x hx).2.2.2.2.2.1, fun x hx => ?_,
      fun x hx a cq => ?_⟩
    · obtain ⟨-, h2, h3, -, h5, -, h7⟩ := hV x hx
      have hmem : D.tauSum r x = 1 → x ∈ D.Theta ε R ν t δ r := fun h =>
        ⟨⟨fun c => (h2 c).le, fun q => (h3 q).le⟩, h⟩
      constructor
      · intro hxr
        have h1 := hxr.2.2.1
        have h4 := hxr.2.2.2
        rw [h7 (hmem h1)] at h4
        obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h4
        rw [zsmul_eq_mul, mul_one] at hm
        rw [← hm] at h5
        have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
        rw [hm0, Int.cast_zero] at hm
        exact Prod.ext (sub_eq_zero.2 h1) hm.symm
      · intro h
        have h1 : D.tauSum r x = 1 := sub_eq_zero.1 (congrArg Prod.fst h)
        have h4 : h' x = 0 := congrArg Prod.snd h
        refine ⟨h2, h3, h1, ?_⟩
        rw [h7 (hmem h1), h4, AddCircle.coe_zero]
    · obtain ⟨h1, -, -, h4, -⟩ := hV x hx
      obtain ⟨u, hu⟩ := h1 (a, fun q : J => cq q.1)
      refine ⟨u, congrArg Prod.fst hu, fun q hq => ?_⟩
      have h := congrFun (congrArg Prod.snd hu) ⟨q, h4 q hq⟩
      exact h
  choose V f hVo hpV hfs hfm hsur using loc
  set W : Set E := {x | x ∈ raw ∧ ∃ p, ∃ hp : p ∈ T.W₀ r n, x ∈ V p hp} with hW
  have hWloc : ∀ p (hp : p ∈ T.W₀ r n), ∀ x ∈ V p hp, x ∈ W ↔ f p hp x = 0 := by
    intro p hp x hx
    rw [← hfm p hp x hx]
    exact ⟨fun h => h.1, fun h => ⟨h, p, hp, hx⟩⟩
  have hsurf : ∀ p (hp : p ∈ T.W₀ r n), ∀ x ∈ V p hp,
      Function.Surjective (fderiv ℝ (f p hp) x) := by
    intro p hp x hx a
    obtain ⟨u, hu, -⟩ := hsur p hp x hx a 0
    exact ⟨u, hu⟩
  have hch' : ∀ z : W, ∃ (p : E) (hp : p ∈ T.W₀ r n), (z : E) ∈ V p hp := fun z => z.2.2
  choose P hP hzP using hch'
  have hchart : ∀ z : W, ∃ s : Smooth.SliceChart E (ℝ × ℝ) W d, (z : E) ∈ s.e.source := fun z =>
    Smooth.exists_sliceChart_of_local (hVo _ (hP z)) (hzP z) (f _ (hP z)) (hfs _ (hP z))
      (hWloc _ (hP z)) (hsurf _ (hP z) _ (hzP z)) hdF
  choose c hz using hchart
  refine ⟨W, c, hz, fun p hp => ⟨hW0raw hp, p, hp, hpV p hp⟩, fun x hx => ?_, ?_⟩
  · refine ⟨⟨⟨fun c => (hx.1.1 c).le, fun q => (hx.1.2.1 q).le⟩, hx.1.2.2.1⟩, hx.1.2.2.2⟩
  intro x cq
  set s := c x with hs
  set y₀ := (s.e x.1).1 with hy₀
  set cq' : Face (D.P1 ε R ν) → ℝ :=
    fun q => if h : D.gfun t q x.1 = 0 then cq ⟨q, h⟩ else 0 with hcq
  obtain ⟨u, hu, hq⟩ := hsur _ (hP x) _ (hzP x) 0 cq'
  have hneg : ∀ q, D.gfun t q x.1 = 0 → -D.dm q u = cq' q := hq
  obtain ⟨v, hv⟩ := Smooth.exists_tangent (hVo _ (hP x)) (f _ (hP x)) (hfs _ (hP x))
    (hWloc _ (hP x)) s (hz x) x.2 (hzP x) (hsurf _ (hP x) _ (hzP x)) hdF hu
  refine ⟨v, funext fun q => ?_⟩
  set ψ : EuclideanSpace ℝ (Fin d) → E := fun y => s.e.symm (y, (0 : ℝ × ℝ)) with hψ
  have h0 : (y₀, (0 : ℝ × ℝ)) = s.e x.1 := s.mk_fst_eq (hz x) x.2
  have htgt : (y₀, (0 : ℝ × ℝ)) ∈ s.e.target := h0 ▸ s.e.map_source (hz x)
  have hψ0 : ψ y₀ = x.1 := by
    change s.e.symm (y₀, 0) = x.1
    rw [h0, s.e.left_inv (hz x)]
  have hψd : DifferentiableAt ℝ ψ y₀ := by
    have h1 : ContDiffOn ℝ ∞ s.e.symm s.e.target := contMDiffOn_iff_contDiffOn.1 s.smooth_symm
    exact ((h1.contDiffAt (s.e.open_target.mem_nhds htgt)).comp y₀
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hev : ((fun w : W => D.gfun t q.1 w.1) ∘ (s.chart x).symm)
      =ᶠ[𝓝 y₀] (D.gfun t q.1 ∘ ψ) := by
    have h1 : ∀ᶠ y in 𝓝 y₀, (y, (0 : ℝ × ℝ)) ∈ s.e.target :=
      (s.e.open_target.preimage (continuous_id.prodMk continuous_const)).mem_nhds htgt
    filter_upwards [h1] with y hy
    exact congrArg (D.gfun t q.1) (s.chart_symm_val x hy)
  change fderiv ℝ ((fun w : W => D.gfun t q.1 w.1) ∘ (s.chart x).symm) y₀ v = cq q
  rw [hev.fderiv_eq]
  have hg : DifferentiableAt ℝ (D.gfun t q.1) (ψ y₀) :=
    ((D.contDiff_gfun q.1).differentiable (by simp)) _
  rw [fderiv_comp y₀ hg hψd, ContinuousLinearMap.comp_apply, hv, hψ0, D.fderiv_gfun,
    hneg q.1 q.2, hcq]
  exact dif_pos q.2

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
