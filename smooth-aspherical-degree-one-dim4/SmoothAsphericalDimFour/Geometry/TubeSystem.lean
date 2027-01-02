/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Compat

/-!
# The system of tubes (`lem:tubes`, all four properties)

`PP` is the cut-off polytope `P`.  `exists_tubeSystem`: for a small `t` there are tubes
`H_S (e, z) = e + σ S e z` of all simplices with projections `π S`, compatible with each other, which keep
the functions `g` that are small and keep `P`, and whose images contain all points of `P` near the plane.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- On a compact set, where `f` is small one is near the zeros of `f`. -/
theorem eventually_mem_of_small {E : Type*} [TopologicalSpace E] [T2Space E] {P V : Set E}
    (hP : IsCompact P) (hV : IsOpen V) {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (h : ∀ x ∈ P, f x = 0 → x ∈ V) : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ P, f x ≤ s → x ∈ V := by
  rcases (P \ V).eq_empty_or_nonempty with e | n
  · refine Eventually.of_forall fun s x hx _ => by_contra fun hxV => ?_
    have : x ∈ P \ V := ⟨hx, hxV⟩
    rw [e] at this
    exact this
  obtain ⟨z, hz, hmin⟩ := (hP.diff hV).exists_isMinOn n hf.continuousOn
  have hpos : 0 < f z := (hf0 z).lt_of_ne fun e => hz.2 (h z hz.1 e.symm)
  filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with s hs x hx hfx
  by_contra hxV
  have h1 : f z ≤ f x := hmin ⟨hx, hxV⟩
  linarith

/-- A neighbourhood of `K × 0` contains all `(e, z)` with `e` near `K` and `z` small. -/
theorem eventually_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsCompact K) {V : Set (E × F)} (hV : IsOpen V)
    (h : K ×ˢ ({0} : Set F) ⊆ V) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ e ∈ cthickening s K, ∀ z : F, ‖z‖ ≤ s → (e, z) ∈ V := by
  obtain ⟨δ, hδ, hsub⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hV h
  filter_upwards [(eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hs (hs0 : 0 < s) e he z hz
  refine hsub ?_
  have he' := cthickening_mono hs K he
  rw [hK.cthickening_eq_biUnion_closedBall hδ.le] at he'
  obtain ⟨y, hy, hey⟩ := mem_iUnion₂.1 he'
  refine mem_cthickening_of_dist_le (e, z) (y, 0) δ _ ⟨hy, rfl⟩ ?_
  rw [Prod.dist_eq]
  exact max_le (mem_closedBall.1 hey) (by rw [dist_zero_right]; exact hz.trans hs)

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t : ℝ}

variable (ε R ν t) in
/-- The polytope with all faces cut off. -/
def PP : Set E := poly (D.P1 ε R ν) ∩ {y | ∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q y}

theorem isCompact_PP (hc : IsCompact (poly (D.P1 ε R ν))) : IsCompact (D.PP ε R ν t) := by
  refine hc.inter_right ?_
  have e : {y | ∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q y}
      = ⋂ q : Face (D.P1 ε R ν), {y | 0 ≤ D.gfun t q y} := by
    ext y
    simp
  rw [e]
  exact isClosed_iInter fun q => isClosed_le continuous_const (D.continuous_gfun q)

theorem mem_KS_iff_PP {S : Finset X} {x : E} :
    x ∈ D.KS ε R ν t S ↔ x ∈ D.PP ε R ν t ∧ ∀ v ∈ S, D.w v x = 0 := by
  rw [D.mem_KS]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- `P` is inside the interior of the first polytope. -/
theorem lt_one_of_mem_PP (ht : 0 < t) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ c, D.P1 ε R ν c (D.pt ∅) < 1) {x : E} (hx : x ∈ D.PP ε R ν t)
    (c : D.Index × (X → Bool × Bool)) : D.P1 ε R ν c x < 1 := by
  refine (hx.1 c).lt_of_ne fun h => ?_
  set u : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - D.P1 ε R ν c with hu
  have hux : ∀ y, u y = 1 - D.P1 ε R ν c y := fun y => rfl
  set F := faceOf (D.P1 ε R ν) {c} with hF
  have hxF : x ∈ convexHull ℝ (F : Set E) := by
    have h1 := mem_convexHull_zero (V := vertices (D.P1 ε R ν)) u
      (fun v hv => by
        rw [hux]
        exact sub_nonneg.2 (mem_poly_of_mem_vertices _ hv c))
      (by rw [convexHull_vertices _ hc]; exact hx.1) (by rw [hux, h, sub_self])
    refine convexHull_mono (fun v hv => ?_) h1
    refine (mem_faceOf _).2 ⟨hv.1, fun j hj => ?_⟩
    rw [mem_singleton_iff] at hj
    have := hv.2
    rw [hux] at this
    rw [hj]
    linarith
  have hull1 : ∀ (l : E →ᵃ[ℝ] ℝ) (V : Finset E), (∀ v ∈ V, l v = 1) →
      ∀ y ∈ convexHull ℝ (V : Set E), l y = 1 := fun l V hl y hy =>
    convexHull_min (t := l ⁻¹' {1}) (fun v hv => hl v hv)
      ((convex_singleton (1 : ℝ)).affine_preimage _) hy
  have hface : IsProperFace (D.P1 ε R ν) F := by
    refine ⟨⟨{c}, singleton_nonempty c, rfl⟩, ?_, fun hsub => ?_⟩
    · rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
      exact ⟨x, hxF⟩
    · have hp : D.pt ∅ ∈ poly (D.P1 ε R ν) := fun c => (hpt c).le
      rw [← convexHull_vertices _ hc] at hp
      refine (hpt c).ne (hull1 _ _ (fun v hv => ?_) _ hp)
      exact ((mem_faceOf _).1 (hsub hv)).2 c rfl
  have hm : meanOn (D.P1 ε R ν) F x = 1 := by
    have hne := activeOn_nonempty _ hface
    have h1 := one_sub_meanOn (D.P1 ε R ν) hne x
    have h2 : ∑ j ∈ activeOn (D.P1 ε R ν) F, (1 - D.P1 ε R ν j x) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hull1 _ _ ((mem_activeOn _).1 hj) x hxF, sub_self]
    rw [h2, mul_zero] at h1
    linarith
  have h1 := hx.2 ⟨F, hface⟩
  unfold gfun at h1
  change 0 ≤ 1 - t ^ (D.dim ⟨F, hface⟩ + 1) - meanOn (D.P1 ε R ν) F x at h1
  have := pow_pos ht (D.dim ⟨F, hface⟩ + 1)
  linarith

theorem gfun_add (q : Face (D.P1 ε R ν)) (x v : E) :
    D.gfun t q (x + v) = D.gfun t q x - D.dm q v := by
  have h := (meanOn (D.P1 ε R ν) q.1).linearMap_vsub (x + v) x
  rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at h
  have h1 : D.dm q v = meanOn (D.P1 ε R ν) q.1 (x + v) - meanOn (D.P1 ε R ν) q.1 x := h
  unfold gfun
  linarith

/-- The system of tubes. -/
structure TubeSystem (ε R ν t : ℝ) where
  σ : ∀ S : Finset X, E → (S → ℂ) →L[ℝ] E
  π : Finset X → E → E
  U : Finset X → Set E
  ρ : ℝ
  ρ_pos : 0 < ρ
  smooth : ∀ S, D.Simp S → ContDiff ℝ ∞ (σ S)
  rinv : ∀ S, D.Simp S → ∀ x, (D.wS S).comp (σ S x) = ContinuousLinearMap.id ℝ (S → ℂ)
  isOpen : ∀ S, IsOpen (U S)
  smooth_π : ∀ S, D.Simp S → ContDiffOn ℝ ∞ (π S) (U S)
  proj : ∀ S, D.Simp S → ∀ e ∈ cthickening ρ (D.KS ε R ν t S), D.wS S e = D.aS S →
    ∀ z : S → ℂ, ‖z‖ ≤ ρ → e + σ S e z ∈ U S ∧ π S (e + σ S e z) = e
  compat : ∀ S T, D.Simp T → S ⊂ T → ∀ e ∈ cthickening ρ (D.KS ε R ν t T), D.wS T e = D.aS T →
    ∀ z : T → ℂ, ‖z‖ ≤ ρ → σ S (e + σ T e z) = (σ T e).comp (ext S T)
  keep : ∀ S, D.Simp S → ∀ e ∈ cthickening ρ (D.KS ε R ν t S), D.wS S e = D.aS S →
    ∀ z : S → ℂ, ‖z‖ ≤ ρ → ∀ q : Face (D.P1 ε R ν),
      D.gfun t q e < ρ ∨ D.gfun t q (e + σ S e z) < ρ →
        D.gfun t q (e + σ S e z) = D.gfun t q e
  mem_iff : ∀ S, D.Simp S → ∀ e ∈ cthickening ρ (D.KS ε R ν t S), D.wS S e = D.aS S →
    ∀ z : S → ℂ, ‖z‖ ≤ ρ → (e + σ S e z ∈ D.PP ε R ν t ↔ e ∈ D.PP ε R ν t)
  image : ∀ S, ∀ p ∈ D.PP ε R ν t, ‖D.wS S p - D.aS S‖ ≤ ρ →
    D.Simp S ∧ p ∈ U S ∧ π S p ∈ D.KS ε R ν t S ∧ π S p + σ S (π S p) (D.wS S p - D.aS S) = p

/-- **The tubes exist.** -/
theorem exists_tubeSystem (hε : 0 < ε) (hν : 0 < ν) (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1) (hvert : ∀ v, D.Simp {v}) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (D.TubeSystem ε R ν t) := by
  classical
  have pick : ∀ p : ℝ → Prop, (∀ᶠ s : ℝ in 𝓝[>] 0, p s) → ∃ s, 0 < s ∧ p s := fun p h => by
    obtain ⟨s, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1⟩
  have below : ∀ δ : ℝ, 0 < δ → ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ δ := fun δ hδ =>
    (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [D.exists_tubes hε hν hc hpt, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  obtain ⟨σ, r, hr, hsm, hri, hkill, hcomp⟩ := ht
  have := Fintype.ofFinite (Face (D.P1 ε R ν))
  have facts : ∀ S : Finset X, ∃ π : E → E, ∃ W : Set E, IsOpen W ∧
      (D.Simp S → ContDiffOn ℝ ∞ π W ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ s : ℝ in 𝓝[>] 0,
        (∀ x ∈ cthickening s (D.KS ε R ν t S), x ∈ W ∧ π x ∈ cthickening ρ (D.KS ε R ν t S) ∧
          D.wS S (π x) = D.aS S ∧ ‖π x - x‖ ≤ ρ ∧ ‖D.wS S x - D.aS S‖ ≤ ρ ∧
          π x + σ S (π x) (D.wS S x - D.aS S) = x) ∧
        ∀ e ∈ cthickening s (D.KS ε R ν t S), D.wS S e = D.aS S → ∀ z : S → ℂ, ‖z‖ ≤ s →
          e + σ S e z ∈ cthickening ρ (D.KS ε R ν t S) ∧ π (e + σ S e z) = e) := by
    intro S
    by_cases hS : D.Simp S
    · obtain ⟨π, W, h1, -, h3, h4⟩ := exists_tube_facts (a := D.aS S) (hsm S hS) (hri S hS)
        (D.isCompact_KS (t := t) hc S) (fun y hy => (D.wS_eq_aS S y).2 (D.mem_KS.1 hy).1.2)
      exact ⟨π, W, h1, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨id, univ, isOpen_univ, fun h => absurd h hS⟩
  choose π W hW hπ using facts
  -- projections of points near the tubes
  have L2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ e ∈ cthickening s (D.KS ε R ν t S),
      D.wS S e = D.aS S → ∀ z : S → ℂ, ‖z‖ ≤ s → e + σ S e z ∈ W S ∧ π S (e + σ S e z) = e := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    swap
    · exact Eventually.of_forall fun _ h => absurd h hS
    obtain ⟨s, hs, h⟩ := pick _ ((hπ S hS).2 1 one_pos)
    filter_upwards [(hπ S hS).2 s hs] with u hu _ e he hAe z hz
    have h1 := hu.2 e he hAe z hz
    exact ⟨(h.1 _ h1.1).1, h1.2⟩
  have L3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ e ∈ cthickening s (D.KS ε R ν t S),
      ∀ z : S → ℂ, ‖z‖ ≤ s → (infDist e (D.KS ε R ν t S) < r ∧
        (∀ c, D.P1 ε R ν c e < 1) ∧ (∀ c, D.P1 ε R ν c (e + σ S e z) < 1) ∧
        ∀ q : Face (D.P1 ε R ν), ‖D.dm q‖ * ‖σ S e z‖ < r / 2) := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    swap
    · exact Eventually.of_forall fun _ h => absurd h hS
    have hsz : Continuous fun p : E × (S → ℂ) => σ S p.1 p.2 :=
      ((hsm S hS).continuous.comp continuous_fst).clm_apply continuous_snd
    set V : Set (E × (S → ℂ)) := {p | infDist p.1 (D.KS ε R ν t S) < r} ∩
      ((⋂ c, {p | D.P1 ε R ν c p.1 < 1}) ∩ ((⋂ c, {p | D.P1 ε R ν c (p.1 + σ S p.1 p.2) < 1}) ∩
        ⋂ q : Face (D.P1 ε R ν), {p | ‖D.dm q‖ * ‖σ S p.1 p.2‖ < r / 2})) with hV
    have hVo : IsOpen V := by
      have := Fintype.ofFinite (D.Index × (X → Bool × Bool))
      refine (isOpen_lt ((continuous_infDist_pt _).comp continuous_fst) continuous_const).inter
        (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
      · exact isOpen_iInter_of_finite fun c => isOpen_lt
          ((D.P1 ε R ν c).continuous_of_finiteDimensional.comp continuous_fst) continuous_const
      · exact isOpen_iInter_of_finite fun c => isOpen_lt
          ((D.P1 ε R ν c).continuous_of_finiteDimensional.comp (continuous_fst.add hsz))
          continuous_const
      · exact isOpen_iInter_of_finite fun q => isOpen_lt (continuous_const.mul hsz.norm)
          continuous_const
    have hKV : D.KS ε R ν t S ×ˢ ({0} : Set (S → ℂ)) ⊆ V := by
      rintro ⟨e, z⟩ ⟨he, hz⟩
      rw [mem_singleton_iff] at hz
      subst hz
      have hP := (D.mem_KS_iff_PP.1 he).1
      have h1 := D.lt_one_of_mem_PP ht0 hc (hpt ∅ D.empty) hP
      refine ⟨?_, mem_iInter.2 h1, mem_iInter.2 fun c => ?_, mem_iInter.2 fun q => ?_⟩
      · change infDist e (D.KS ε R ν t S) < r
        rwa [infDist_zero_of_mem he]
      · change D.P1 ε R ν c (e + σ S e 0) < 1
        rw [map_zero, add_zero]
        exact h1 c
      · change ‖D.dm q‖ * ‖σ S e 0‖ < r / 2
        rw [map_zero, norm_zero, mul_zero]
        linarith
    filter_upwards [eventually_pair (D.isCompact_KS hc S) hVo hKV] with s hs _ e he z hz
    obtain ⟨h1, h2, h3, h4⟩ := hs e he z hz
    exact ⟨h1, mem_iInter.1 h2, mem_iInter.1 h3, mem_iInter.1 h4⟩
  obtain ⟨ρ0, hρ0, ⟨⟨hρr, M2⟩, M3⟩⟩ := pick _ (((below (r / 2) (by linarith)).and L2).and L3)
  -- points of `P` near the planes
  have L5 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ S, D.Simp S → ∀ x ∈ cthickening s (D.KS ε R ν t S),
      x ∈ W S ∧ π S x ∈ cthickening ρ0 (D.KS ε R ν t S) ∧ D.wS S (π S x) = D.aS S ∧
        π S x + σ S (π S x) (D.wS S x - D.aS S) = x := by
    refine eventually_all.2 fun S => ?_
    by_cases hS : D.Simp S
    · exact ((hπ S hS).2 ρ0 hρ0).mono fun _ h _ x hx =>
        ⟨(h.1 x hx).1, (h.1 x hx).2.1, (h.1 x hx).2.2.1, (h.1 x hx).2.2.2.2.2⟩
    · exact Eventually.of_forall fun _ h => absurd h hS
  obtain ⟨s5, hs5, L5⟩ := pick _ L5
  have L4 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ S, ∀ p ∈ D.PP ε R ν t, ‖D.wS S p - D.aS S‖ ≤ s →
      p ∈ thickening s5 (D.KS ε R ν t S) := by
    refine eventually_all.2 fun S => ?_
    refine eventually_mem_of_small (D.isCompact_PP hc) isOpen_thickening
      (f := fun p => ‖D.wS S p - D.aS S‖) ((D.wS S).continuous.sub continuous_const).norm
      (fun _ => norm_nonneg _) fun x hx h => self_subset_thickening hs5 _ ?_
    rw [norm_eq_zero, sub_eq_zero, D.wS_eq_aS] at h
    exact D.mem_KS_iff_PP.2 ⟨hx, h⟩
  obtain ⟨ρ, hρ, hρ0', M4⟩ := pick _ ((below ρ0 hρ0).and L4)
  have keep : ∀ S, D.Simp S → ∀ e ∈ cthickening ρ0 (D.KS ε R ν t S), ∀ z : S → ℂ, ‖z‖ ≤ ρ0 →
      ∀ q : Face (D.P1 ε R ν),
        (D.gfun t q e ≤ r → D.gfun t q (e + σ S e z) = D.gfun t q e) ∧
        |D.gfun t q (e + σ S e z) - D.gfun t q e| ≤ r / 2 := by
    intro S hS e he z hz q
    obtain ⟨h1, -, -, h4⟩ := M3 S hS e he z hz
    refine ⟨fun hg => ?_, ?_⟩
    · have h5 := DFunLike.congr_fun (hkill S hS e h1.le q hg) z
      change D.dm q (σ S e z) = 0 at h5
      rw [D.gfun_add, h5, sub_zero]
    · rw [D.gfun_add, sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
      exact ((D.dm q).le_opNorm _).trans (h4 q).le
  have memP : ∀ S, D.Simp S → ∀ e ∈ cthickening ρ0 (D.KS ε R ν t S), ∀ z : S → ℂ, ‖z‖ ≤ ρ0 →
      (e + σ S e z ∈ D.PP ε R ν t ↔ e ∈ D.PP ε R ν t) := by
    intro S hS e he z hz
    obtain ⟨-, h2, h3, -⟩ := M3 S hS e he z hz
    have hg : ∀ q : Face (D.P1 ε R ν), (0 ≤ D.gfun t q (e + σ S e z) ↔ 0 ≤ D.gfun t q e) := by
      intro q
      obtain ⟨k1, k2⟩ := keep S hS e he z hz q
      by_cases h : D.gfun t q e ≤ r
      · rw [k1 h]
      · have := (abs_le.1 k2).1
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    exact ⟨fun h => ⟨fun c => (h2 c).le, fun q => (hg q).1 (h.2 q)⟩,
      fun h => ⟨fun c => (h3 c).le, fun q => (hg q).2 (h.2 q)⟩⟩
  have up : ∀ S : Finset X, cthickening ρ (D.KS ε R ν t S) ⊆ cthickening ρ0 (D.KS ε R ν t S) :=
    fun S => cthickening_mono hρ0' _
  have hρρ : ρ ≤ r := hρ0'.trans (hρr.trans (by linarith))
  refine ⟨⟨σ, π, W, ρ, hρ, hsm, hri, hW, fun S hS => (hπ S hS).1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro S hS e he hAe z hz
    exact M2 S hS e (up S he) hAe z (hz.trans hρ0')
  · intro S T hT h e he hAe z hz
    exact hcomp S T hT h e (cthickening_mono hρρ _ he) hAe z (hz.trans hρρ)
  · intro S hS e he _ z hz q h
    obtain ⟨k1, k2⟩ := keep S hS e (up S he) z (hz.trans hρ0') q
    refine k1 ?_
    rcases h with h | h
    · linarith
    · have := (abs_le.1 k2).1
      linarith
  · exact fun S hS e he _ z hz => memP S hS e (up S he) z (hz.trans hρ0')
  · intro S p hp hA
    have hth := M4 S p hp hA
    have hK : (D.KS ε R ν t S).Nonempty := by
      obtain ⟨y, hy, -⟩ := mem_thickening_iff.1 hth
      exact ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hK
    have hS : D.Simp S := by
      obtain ⟨⟨hP, h0⟩, -⟩ := D.mem_KS.1 hy
      refine D.flag _ fun v hv u hu => ?_
      intro inst
      have goal : D.Simp {v, u} := by
        by_cases hvu : v = u
        · subst hvu
          simpa using hvert v
        · by_contra h
          refine D.not_both_nonneg hε hν.le hP hvu h ⟨?_, ?_⟩
          · rw [h0 v hv]
            exact le_rfl
          · rw [h0 u hu]
            exact le_rfl
      convert goal
    obtain ⟨hpW, he, heA, hx⟩ := L5 S hS p (thickening_subset_cthickening _ _ hth)
    have heK : π S p ∈ D.KS ε R ν t S := by
      have h2 := (memP S hS _ he _ (hA.trans hρ0')).1 (by rwa [hx])
      exact D.mem_KS_iff_PP.2 ⟨h2, (D.wS_eq_aS S _).1 heA⟩
    exact ⟨hS, hpW, heK, hx⟩

end PlaneData

end SmoothAsphericalDimFour.Geometry
